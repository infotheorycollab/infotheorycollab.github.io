/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompressionMain

/-!
# Proposition 1 (Global Multi-Cell Assembly): Localized Moment Compression

Completes Proposition 1 (`prop:moment-compression`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Shifted moment matching and log-sum convexity of `relativeTerm` / `countableRelativeEntropy`.
2. Exact mixture MI identity:
   `I(∑_t λ_t P_t; W) - ∑_t λ_t I(P_t; W) = ∑_t λ_t D(Q_t ‖ Q)`.
3. Cellwise sparse moment-matching KL bound `∑_t λ_t D(Q_t ‖ Q_cell) ≤ 8 η (1 + log(1/η))`.
4. **Main Theorem (`proposition1_moment_compression`)**:
   For any `A > 0`, `λ₀ ≥ 0`, `S = 2(√(A+λ₀) - √λ₀)`, finite prior `(pts, w)` on `[0, A]`,
   and integers `m ≥ 2`, `J ≥ 1` with `θ = e S^2 / (m J^2) ≤ 1/4` and `η = θ^(m/2)`,
   there exists a weight vector `w' : ProbDist (Fin n)` on the same atoms supported on at most
   `m * J` atoms of `supp(w)`, with the exact same mean as `w`, such that
   `dtpcMINats λ₀ pts w - dtpcMINats λ₀ pts w' ≤ 8 η (1 + log(1 / η))`.
5. **Corollary (`proposition1_eps_optimal`)**:
   For every `ε ∈ (0, 1/2]`, `λ₀ ≥ 0`, `A > 0`, `μ ∈ [0, A]`, there exists a feasible finite
   input with capacity gap at most `ε` nats and support cardinality at most `m * J = O(S √log(1/ε) + log(1/ε))`.
-/

open scoped BigOperators Topology Classical
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: Shifted moment matching and log-sum convexity of `relativeTerm` -/

/-- If `∑ i, Δ i * u i ^ r = 0` for all `r < m`, then `∑ i, Δ i * (u i - c) ^ r = 0` for all `r < m`. -/
lemma moment_matching_shift {n m : ℕ} (u Δ : Fin n → ℝ) (c : ℝ)
    (hmom : ∀ r < m, ∑ i : Fin n, Δ i * u i ^ r = 0) :
    ∀ r < m, ∑ i : Fin n, Δ i * (u i - c) ^ r = 0 := by
  intro r hr
  have hexp : ∀ i : Fin n, Δ i * (u i - c) ^ r =
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℝ) * (-c) ^ (r - k)) * (Δ i * u i ^ k) := by
    intro i
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.mul_sum]
  have hkm : k < m := by have := Finset.mem_range.mp hk; omega
  rw [hmom k hkm, mul_zero]

/-- Pointwise log-sum inequality for `relativeTerm`:
    for `a₁, a₂ ≥ 0` and `b₁, b₂ > 0`,
    `relativeTerm (a₁ + a₂) (b₁ + b₂) ≤ relativeTerm a₁ b₁ + relativeTerm a₂ b₂`. -/
lemma relativeTerm_add_le {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    relativeTerm (a₁ + a₂) (b₁ + b₂) ≤ relativeTerm a₁ b₁ + relativeTerm a₂ b₂ := by
  unfold relativeTerm
  have hb : 0 < b₁ + b₂ := add_pos hb₁ hb₂
  -- Suffices to show `(a₁ + a₂) log((a₁+a₂)/(b₁+b₂)) ≤ a₁ log(a₁/b₁) + a₂ log(a₂/b₂)`
  -- i.e. `a₁ (log(a₁+a₂) - log(b₁+b₂) - log a₁ + log b₁) + a₂ (...) ≤ 0`
  have hterm : ∀ {a b A B : ℝ}, 0 ≤ a → 0 < b → a ≤ A → 0 < B → b ≤ B →
      a * (Real.log A - Real.log B) - a * (Real.log a - Real.log b) ≤ A * (b / B) - a := by
    intro a b A B ha hb haA hB hbB
    rcases ha.eq_or_lt with rfl | ha'
    · simp; positivity
    · have hA : 0 < A := lt_of_lt_of_le ha' haA
      have harg : 0 < (A * b) / (a * B) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hlog_eq : Real.log ((A * b) / (a * B)) =
          (Real.log A - Real.log B) - (Real.log a - Real.log b) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hA.ne' hb.ne', Real.log_mul ha'.ne' hB.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog ha'.le
      have hcalc : a * ((A * b) / (a * B) - 1) = A * (b / B) - a := by
        field_simp
      linarith
  have h1 := hterm ha₁ hb₁ (le_add_of_nonneg_right ha₂) hb (le_add_of_nonneg_right hb₂.le)
  have h2 := hterm ha₂ hb₂ (le_add_of_nonneg_left ha₁) hb (le_add_of_nonneg_left hb₁.le)
  have hsum_frac : (a₁ + a₂) * (b₁ / (b₁ + b₂)) + (a₁ + a₂) * (b₂ / (b₁ + b₂)) = a₁ + a₂ := by
    have hbne : b₁ + b₂ ≠ 0 := hb.ne'
    field_simp
  linarith

/-- Scaling identity for `relativeTerm`: for `w > 0`, `a ≥ 0`, `b > 0`,
    `relativeTerm (w * a) (w * b) = w * relativeTerm a b`. -/
lemma relativeTerm_mul_left {w a b : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 < b) :
    relativeTerm (w * a) (w * b) = w * relativeTerm a b := by
  unfold relativeTerm
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · rw [Real.log_mul hw.ne' ha'.ne', Real.log_mul hw.ne' hb.ne']
    ring

/-- Adding a common nonnegative background `R ≥ 0` contracts `relativeTerm`:
    for `R ≥ 0`, `W > 0`, `a ≥ 0`, `b > 0`,
    `relativeTerm (R + W * a) (R + W * b) ≤ W * relativeTerm a b`. -/
lemma relativeTerm_add_mul_le {R W a b : ℝ} (hR : 0 ≤ R) (hW : 0 < W)
    (ha : 0 ≤ a) (hb : 0 < b) :
    relativeTerm (R + W * a) (R + W * b) ≤ W * relativeTerm a b := by
  rcases hR.eq_or_lt with rfl | hR'
  · simpa using (relativeTerm_mul_left hW ha hb).le
  · have h1 := relativeTerm_add_le hR'.le (mul_nonneg hW.le ha) hR' (mul_pos hW hb)
    have hRR : relativeTerm R R = 0 := by unfold relativeTerm; ring
    rw [hRR, zero_add, relativeTerm_mul_left hW ha hb] at h1
    exact h1

/-- Summed contraction of KL under adding a common nonnegative background `R`. -/
lemma countableRelativeEntropy_add_mul_le {R a b : ℕ → ℝ} {W : ℝ}
    (hR : ∀ y, 0 ≤ R y) (hW : 0 < W) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 < b y)
    (hsum : Summable (fun y => relativeTerm (a y) (b y))) :
    countableRelativeEntropy (fun y => R y + W * a y) (fun y => R y + W * b y) ≤
      W * countableRelativeEntropy a b := by
  unfold countableRelativeEntropy
  rw [← tsum_mul_left]
  have hs_rhs : Summable (fun y => W * relativeTerm (a y) (b y)) := hsum.mul_left W
  have hnn : ∀ y, 0 ≤ relativeTerm (R y + W * a y) (R y + W * b y) := fun y =>
    relativeTerm_nonneg (add_nonneg (hR y) (mul_nonneg hW.le (ha y)))
      (add_pos_of_nonneg_of_pos (hR y) (mul_pos hW (hb y)))
  have hle : ∀ y, relativeTerm (R y + W * a y) (R y + W * b y) ≤ W * relativeTerm (a y) (b y) :=
    fun y => relativeTerm_add_mul_le (hR y) hW (ha y) (hb y)
  exact (Summable.of_nonneg_of_le hnn hle hs_rhs).tsum_le_tsum hle hs_rhs

/-- Pointwise mixture identity for `relativeTerm`:
    if `lam t ≥ 0`, `∑ t, lam t = 1`, `Q_t t ≥ 0`, `Q_cell = ∑ t, lam t * Q_t t`, and `R > 0`,
    then `∑ t, lam t * relativeTerm (Q_t t) Q_cell ≤ ∑ t, lam t * relativeTerm (Q_t t) R`. -/
lemma sum_relativeTerm_le_of_mix {K : ℕ} {lam Q_t : Fin K → ℝ} {R : ℝ}
    (hlam_nn : ∀ t, 0 ≤ lam t) (hlam_sum : ∑ t : Fin K, lam t = 1)
    (hQt_nn : ∀ t, 0 ≤ Q_t t) (hR : 0 < R) :
    let Q_cell := ∑ t : Fin K, lam t * Q_t t
    ∑ t : Fin K, lam t * relativeTerm (Q_t t) Q_cell ≤
      ∑ t : Fin K, lam t * relativeTerm (Q_t t) R := by
  intro Q_cell
  have hQcell_nn : 0 ≤ Q_cell := Finset.sum_nonneg fun t _ => mul_nonneg (hlam_nn t) (hQt_nn t)
  rcases hQcell_nn.eq_or_lt with hzero | hpos
  · -- Q_cell = 0 implies lam t * Q_t t = 0 for all t
    have h0 : ∀ t : Fin K, lam t * Q_t t = 0 := fun t =>
      le_antisymm (by
        have hle := Finset.single_le_sum (f := fun s => lam s * Q_t s)
          (fun s _ => mul_nonneg (hlam_nn s) (hQt_nn s)) (Finset.mem_univ t)
        linarith) (mul_nonneg (hlam_nn t) (hQt_nn t))
    have hLHS : ∑ t : Fin K, lam t * relativeTerm (Q_t t) Q_cell = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases (hlam_nn t).eq_or_lt with hl0 | hlpos
      · simp [← hl0]
      · have hq0 : Q_t t = 0 := by
          have := h0 t; nlinarith
        rw [hq0, ← hzero]; unfold relativeTerm; simp
    rw [hLHS]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hlam_nn t) (relativeTerm_nonneg (hQt_nn t) hR)
  · -- Q_cell > 0: exact identity `RHS - LHS = relativeTerm Q_cell R ≥ 0`
    have hdiff : (∑ t : Fin K, lam t * relativeTerm (Q_t t) R) -
        (∑ t : Fin K, lam t * relativeTerm (Q_t t) Q_cell) = relativeTerm Q_cell R := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ t : Fin K,
          lam t * relativeTerm (Q_t t) R - lam t * relativeTerm (Q_t t) Q_cell =
            (lam t * Q_t t) * (Real.log Q_cell - Real.log R) + lam t * (R - Q_cell) := by
        intro t; unfold relativeTerm; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
      unfold relativeTerm; dsimp [Q_cell]; ring
    linarith [relativeTerm_nonneg hpos.le hR]

/-! ### Part 2: Exact Mixture Mutual Information Identity -/

/-- Exact mixture MI identity: if `w` is the convex combination `∑ t, lam t * w_t t`,
    and `q = mixLaw w (poissonRows u hu)` has strictly positive PMF (which holds whenever
    some atom has `u i > 0` and `w.pmf i > 0`), then
    `countableMI w p - ∑ t, lam t * countableMI (w_t t) p = ∑ t, lam t * D(mixLaw (w_t t) p ‖ q)`. -/
lemma countableMI_sub_avg_eq_avg_KL {n K : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (w : ProbDist (Fin n)) (lam : Fin K → ℝ) (hlam_nn : ∀ t, 0 ≤ lam t)
    (hlam_sum : ∑ t : Fin K, lam t = 1)
    (w_t : Fin K → ProbDist (Fin n))
    (hmix : ∀ i : Fin n, w.pmf i = ∑ t : Fin K, lam t * (w_t t).pmf i)
    (hpos_atom : ∃ i : Fin n, 0 < w.pmf i ∧ 0 < u i) :
    let p := poissonRows u hu
    countableMI w p - ∑ t : Fin K, lam t * countableMI (w_t t) p =
      ∑ t : Fin K, lam t * countableRelativeEntropy (mixLaw (w_t t) p).pmf (mixLaw w p).pmf := by
  intro p
  obtain ⟨i₀, hi₀w, hi₀u⟩ := hpos_atom
  have hlog : ∀ i : Fin n,
      Summable (fun y : ℕ => (p i).pmf y * Real.log ((mixLaw w p).pmf y)) :=
    fun i => poissonOutput_crossEntropy_summable u hu w i₀ hi₀w hi₀u (hu i)
  have hMI_w := countableMI_eq_average_relative w p (mixLaw w p) hlog
  have hKL_self : countableRelativeEntropy (mixLaw w p).pmf (mixLaw w p).pmf = 0 := by
    unfold countableRelativeEntropy relativeTerm
    simp
  rw [hKL_self, sub_zero] at hMI_w
  have hMI_t : ∀ t : Fin K,
      countableMI (w_t t) p =
        (∑ i : Fin n, (w_t t).pmf i * countableRelativeEntropy (p i).pmf (mixLaw w p).pmf) -
          countableRelativeEntropy (mixLaw (w_t t) p).pmf (mixLaw w p).pmf :=
    fun t => countableMI_eq_average_relative (w_t t) p (mixLaw w p) hlog
  simp_rw [hMI_t, mul_sub, Finset.sum_sub_distrib]
  have hswap : ∑ t : Fin K, lam t *
      (∑ i : Fin n, (w_t t).pmf i * countableRelativeEntropy (p i).pmf (mixLaw w p).pmf) =
      ∑ i : Fin n, w.pmf i * countableRelativeEntropy (p i).pmf (mixLaw w p).pmf := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmix i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hMI_w, hswap]
  ring

/-! ### Part 3: Cellwise Compression Lemma -/

/-- For a single cell of indices `S_cell ⊆ Fin n` with intensities in `[a, c]` (`0 ≤ a ≤ c`,
    `0 < c`, `(c - a)^2 / c ≤ D^2`, `D > 0`) and parameters `m ≥ 2`, `θ = e D^2 / m ≤ 1/4`,
    `η = θ^(m/2)`, we can compress `w` inside `S_cell` to at most `m` nonzero weights,
    preserving weights outside `S_cell`, support inclusion, and exact mean, while losing at most
    `W_cell * 8 η (1 + log(1 / η))` nats of mutual information. -/
lemma compress_one_cell {n m : ℕ} (hm : 2 ≤ m)
    {lam₀ a c D : ℝ} (hlam₀ : 0 ≤ lam₀) (ha : 0 ≤ a) (hc : 0 < c) (hac : a ≤ c) (hD : 0 < D)
    (hcell_geom : (c - a) ^ 2 / c ≤ D ^ 2)
    (hθ4 : Real.exp 1 * D ^ 2 / (m : ℝ) ≤ 1 / 4)
    (pts : Fin n → ℝ) (hpts : ∀ i, 0 ≤ pts i)
    (w : ProbDist (Fin n))
    (hpos_atom : ∃ i : Fin n, 0 < w.pmf i ∧ 0 < pts i + lam₀)
    (S_cell : Finset (Fin n))
    (hS_bounds : ∀ i ∈ S_cell, a ≤ pts i + lam₀ ∧ pts i + lam₀ ≤ c) :
    let θ := Real.exp 1 * D ^ 2 / (m : ℝ)
    let η := θ ^ ((m : ℝ) / 2)
    ∃ w' : ProbDist (Fin n),
      (∀ i ∉ S_cell, w'.pmf i = w.pmf i) ∧
      (∀ i, w.pmf i = 0 → w'.pmf i = 0) ∧
      (S_cell.filter (fun i => w'.pmf i ≠ 0)).card ≤ m ∧
      (∑ i : Fin n, w'.pmf i * pts i = ∑ i : Fin n, w.pmf i * pts i) ∧
      dtpcMINats lam₀ pts w - dtpcMINats lam₀ pts w' ≤
        (∑ i ∈ S_cell, w.pmf i) * (8 * η * (1 + Real.log (1 / η))) := by
  intro θ η
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hη0 : 0 < η := Real.rpow_pos_of_pos hθ0 _
  have hη4 : η ≤ 1 / 4 := by
    dsimp [η]
    have h1 : (1 : ℝ) ≤ (m : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc θ ^ ((m : ℝ) / 2)
        ≤ θ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hθ0 (by linarith) h1
      _ = θ := Real.rpow_one θ
      _ ≤ 1 / 4 := hθ4
  have hη_sq : η ^ 2 = θ ^ m := by
    dsimp [η]
    rw [← Real.rpow_natCast (θ ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul hθ0.le]
    have hexp : (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = (m : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  set W : ℝ := ∑ i ∈ S_cell, w.pmf i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => w.nonneg i
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · -- Empty cell weight: `w` already has 0 weight in `S_cell`
    have hzero : ∀ i ∈ S_cell, w.pmf i = 0 := fun i hi =>
      le_antisymm (by
        have hle := Finset.single_le_sum (f := w.pmf) (fun j _ => w.nonneg j) hi
        linarith) (w.nonneg i)
    refine ⟨w, fun _ _ => rfl, fun _ h => h, ?_, rfl, by simp [← hW0]⟩
    have hempty : S_cell.filter (fun i => w.pmf i ≠ 0) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      exact hzero i
    rw [hempty, Finset.card_empty]; omega
  -- Nonempty cell: `W > 0`. Enumerate the positive-weight atoms in `S_cell` as `Fin k`
  let S_pos := S_cell.filter (fun i => w.pmf i ≠ 0)
  let e : Fin S_pos.card ≃ S_pos := (Fintype.equivFinOfCardEq (Fintype.card_coe S_pos)).symm
  let u_cell : Fin S_pos.card → ℝ := fun j => pts (e j).1 + lam₀
  let p_cell : Fin S_pos.card → ℝ := fun j => w.pmf (e j).1 / W
  have hp_nn : ∀ j, 0 ≤ p_cell j := fun j => div_nonneg (w.nonneg _) hW_pos.le
  have hp_sum : ∑ j : Fin S_pos.card, p_cell j = 1 := by
    dsimp [p_cell]
    rw [← Finset.sum_div]
    have hsum_eq : ∑ j : Fin S_pos.card, w.pmf (e j).1 = W := by
      rw [Equiv.sum_comp e (fun x : S_pos => w.pmf x.1), Finset.sum_coe_sort S_pos w.pmf]
      refine Finset.sum_subset (Finset.filter_subset _ S_cell) fun i hi hni => ?_
      simp only [S_pos, Finset.mem_filter, not_and, not_not] at hni
      exact hni hi
    rw [hsum_eq, div_self hW_pos.ne']
  -- Apply Carathéodory sparse moment-matching decomposition on `Fin S_pos.card`
  obtain ⟨K, lam, q, hlam_nn, hlam_sum, hq_nn, hq_sum, hq_card, hq_mom, hq_rec⟩ :=
    exists_sparse_moment_matching_convex_decomp (by omega : 1 ≤ m) u_cell p_cell hp_nn hp_sum
  -- Embed each `q t` back into a global `ProbDist (Fin n)` keeping weights outside `S_cell` fixed
  let w_glob_pmf : Fin K → Fin n → ℝ := fun t i =>
    if hi : i ∈ S_pos then W * q t (e.symm ⟨i, hi⟩)
    else if i ∈ S_cell then 0
    else w.pmf i
  have hw_glob_nn : ∀ t i, 0 ≤ w_glob_pmf t i := fun t i => by
    dsimp [w_glob_pmf]
    split_ifs
    · exact mul_nonneg hW_pos.le (hq_nn t _)
    · exact le_rfl
    · exact w.nonneg i
  have hw_glob_sum : ∀ t, ∑ i : Fin n, w_glob_pmf t i = 1 := by
    intro t
    have hsplit : ∑ i : Fin n, w_glob_pmf t i =
        (∑ i ∈ S_pos, w_glob_pmf t i) + (∑ i ∈ Finset.univ \ S_pos, w_glob_pmf t i) := by
      have h := (Finset.sum_add_sum_compl S_pos (w_glob_pmf t)).symm
      have hcompl : (S_posᶜ : Finset (Fin n)) = Finset.univ \ S_pos := by ext i; simp
      rwa [hcompl] at h
    rw [hsplit]
    have h1 : ∑ i ∈ S_pos, w_glob_pmf t i = W := by
      have hcongr : ∑ i ∈ S_pos, w_glob_pmf t i = ∑ x : S_pos, W * q t (e.symm x) := by
        rw [← Finset.sum_coe_sort S_pos (w_glob_pmf t)]
        refine Finset.sum_congr rfl fun x _ => by simp [w_glob_pmf, x.2]
      rw [hcongr, ← Finset.mul_sum, Equiv.sum_comp e.symm (q t), hq_sum t, mul_one]
    have h2 : ∑ i ∈ Finset.univ \ S_pos, w_glob_pmf t i = 1 - W := by
      have hcongr2 : ∑ i ∈ Finset.univ \ S_cell, w_glob_pmf t i =
          ∑ i ∈ Finset.univ \ S_cell, w.pmf i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hniC : i ∉ S_cell := (Finset.mem_sdiff.mp hi).2
        have hniP : i ∉ S_pos := fun hp => hniC (Finset.mem_filter.mp hp).1
        simp [w_glob_pmf, hniP, hniC]
      have htot : ∑ i ∈ Finset.univ \ S_cell, w.pmf i = 1 - W := by
        have h := Finset.sum_add_sum_compl S_cell w.pmf
        rw [w.sum_one] at h
        have hcompl : (S_cellᶜ : Finset (Fin n)) = Finset.univ \ S_cell := by ext i; simp
        rw [hcompl] at h
        linarith
      have hsum_sdiff : ∑ i ∈ Finset.univ \ S_pos, w_glob_pmf t i =
          ∑ i ∈ Finset.univ \ S_cell, w_glob_pmf t i := by
        symm
        refine Finset.sum_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.filter_subset _ _)) ?_
        intro i hi hni
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi hni
        have hiC : i ∈ S_cell := by by_contra hc'; exact hni hc'
        simp [w_glob_pmf, hi, hiC]
      rw [hsum_sdiff, hcongr2, htot]
    linarith
  let w_t : Fin K → ProbDist (Fin n) := fun t =>
    { pmf := w_glob_pmf t, nonneg := hw_glob_nn t, sum_one := hw_glob_sum t }
  -- Verify `w.pmf i = ∑ t, lam t * (w_t t).pmf i`
  have hmix : ∀ i : Fin n, w.pmf i = ∑ t : Fin K, lam t * (w_t t).pmf i := by
    intro i
    dsimp [w_t, w_glob_pmf]
    by_cases hiP : i ∈ S_pos
    · simp only [hiP, ↓reduceDIte]
      have h1 : ∑ t : Fin K, lam t * (W * q t (e.symm ⟨i, hiP⟩)) =
          W * ∑ t : Fin K, lam t * q t (e.symm ⟨i, hiP⟩) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1, hq_rec (e.symm ⟨i, hiP⟩)]
      dsimp [p_cell]
      rw [Equiv.apply_symm_apply, mul_div_cancel₀ _ hW_pos.ne']
    · by_cases hiC : i ∈ S_cell
      · simp only [hiP, hiC, ↓reduceDIte, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        by_contra hne
        exact hiP (Finset.mem_filter.mpr ⟨hiC, hne⟩)
      · simp only [hiP, hiC, ↓reduceDIte, ↓reduceIte, ← Finset.sum_mul, hlam_sum, one_mul]
  -- Step 1: Bound cellwise KL average `∑ t, lam t * D(Q_t ‖ Q_cell) ≤ 8 η (1 + log(1/η))`
  let Q_cell : ℕ → ℝ := fun y => ∑ j : Fin S_pos.card, p_cell j * poissonPmf (u_cell j) y
  let Q_t_cell : Fin K → ℕ → ℝ := fun t y => ∑ j : Fin S_pos.card, q t j * poissonPmf (u_cell j) y
  let R_tilt : ℕ → ℝ := fun y => (1 - η) * Q_cell y + η * poissonPmf c y
  have hQcell_nn : ∀ y, 0 ≤ Q_cell y := fun y =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j)
      (poissonPmf_nonneg (add_nonneg (hpts _) hlam₀) y)
  have hQt_nn : ∀ t y, 0 ≤ Q_t_cell t y := fun t y =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hq_nn t j)
      (poissonPmf_nonneg (add_nonneg (hpts _) hlam₀) y)
  have hQt_hasSum : ∀ t, HasSum (Q_t_cell t) 1 := fun t => by
    have hs := hasSum_sum (s := Finset.univ) fun j : Fin S_pos.card => fun _ =>
      (poissonPmf_hasSum_one (add_nonneg (hpts (e j).1) hlam₀)).mul_left (q t j)
    simpa [Q_t_cell, hq_sum t] using hs
  have hR_pos : ∀ y, 0 < R_tilt y := fun y =>
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hQcell_nn y)) (poissonPmf_pos hc y |> mul_pos hη0)
  have hcell_kl_avg : ∑ t : Fin K, lam t * countableRelativeEntropy (Q_t_cell t) Q_cell ≤
      8 * η * (1 + Real.log (1 / η)) := by
    -- For each `t`, bound `D(R_t ‖ R_tilt) ≤ ((1 - η)^2 / η) * (4 θ^m / (1 - θ))`
    have hRt_bound : ∀ t : Fin K,
        Summable (fun y => relativeTerm ((1 - η) * Q_t_cell t y + η * poissonPmf c y) (R_tilt y)) ∧
        countableRelativeEntropy (fun y => (1 - η) * Q_t_cell t y + η * poissonPmf c y) R_tilt ≤
          (1 - η) ^ 2 / η * (4 * θ ^ m / (1 - θ)) := by
      intro t
      have hchi_le : ∑' y : ℕ, (Q_t_cell t y - Q_cell y) ^ 2 / poissonPmf c y ≤
          4 * θ ^ m / (1 - θ) := by
        have h1 := moment_matching_chi2_le (by omega : 1 ≤ m) ha hc hac hD.le hcell_geom
          u_cell p_cell (q t)
          (fun j => hS_bounds (e j).1 (Finset.mem_filter.mp (e j).2).1)
          (by
            calc ∑ j : Fin S_pos.card, |q t j - p_cell j|
                ≤ ∑ j : Fin S_pos.card, (|q t j| + |p_cell j|) :=
                  Finset.sum_le_sum fun j _ => abs_sub _ _
              _ = (∑ j : Fin S_pos.card, q t j) + (∑ j : Fin S_pos.card, p_cell j) := by
                  rw [Finset.sum_add_distrib]
                  congr 1 <;> refine Finset.sum_congr rfl fun j _ => abs_of_nonneg (by first | exact hq_nn t j | exact hp_nn j)
              _ = 2 := by rw [hq_sum t, hp_sum]; norm_num)
          (moment_matching_shift u_cell (fun j => q t j - p_cell j) c (fun r hr => by
            simp_rw [sub_mul, Finset.sum_sub_distrib, hq_mom t r hr, sub_self]))
          (by linarith)
        have hdiff_eq : ∀ y : ℕ, (Q_t_cell t y - Q_cell y) ^ 2 / poissonPmf c y =
            (∑ j : Fin S_pos.card, (q t j - p_cell j) * poissonPmf (u_cell j) y) ^ 2 / poissonPmf c y := by
          intro y; dsimp [Q_t_cell, Q_cell]; rw [← Finset.sum_sub_distrib]
          congr 2; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hdiff_eq]
        exact h1
      have hchi_sum : Summable (fun y : ℕ => (Q_t_cell t y - Q_cell y) ^ 2 / poissonPmf c y) := by
        -- From the Gram expansion in `moment_matching_chi2_le`, each pair is summable!
        have hpt : ∀ y : ℕ, (Q_t_cell t y - Q_cell y) ^ 2 / poissonPmf c y =
            ∑ i : Fin S_pos.card, ∑ j : Fin S_pos.card,
              ((q t i - p_cell i) * (q t j - p_cell j)) *
                (poissonPmf (u_cell i) y * poissonPmf (u_cell j) y / poissonPmf c y) := by
          intro y
          dsimp [Q_t_cell, Q_cell]
          rw [← Finset.sum_sub_distrib]
          have hsub : ∀ i, q t i * poissonPmf (u_cell i) y - p_cell i * poissonPmf (u_cell i) y =
              (q t i - p_cell i) * poissonPmf (u_cell i) y := fun i => by ring
          simp_rw [hsub, sq, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hpt]
        exact summable_sum fun i _ => summable_sum fun j _ =>
          ((hasSum_poissonPmf_chi2_gram hc).mul_left _).summable
      have hRt_chi_le : ∀ y : ℕ,
          (((1 - η) * Q_t_cell t y + η * poissonPmf c y) - R_tilt y) ^ 2 / R_tilt y ≤
            ((1 - η) ^ 2 / η) * ((Q_t_cell t y - Q_cell y) ^ 2 / poissonPmf c y) := by
        intro y
        have hnum : ((1 - η) * Q_t_cell t y + η * poissonPmf c y) - R_tilt y =
            (1 - η) * (Q_t_cell t y - Q_cell y) := by dsimp [R_tilt]; ring
        rw [hnum, mul_pow]
        have hden : η * poissonPmf c y ≤ R_tilt y := by
          dsimp [R_tilt]; linarith [mul_nonneg (show 0 ≤ 1 - η by linarith) (hQcell_nn y)]
        have h1 : (1 - η) ^ 2 * (Q_t_cell t y - Q_cell y) ^ 2 / R_tilt y ≤
            (1 - η) ^ 2 * (Q_t_cell t y - Q_cell y) ^ 2 / (η * poissonPmf c y) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hη0 (poissonPmf_pos hc y)) hden
        have h2 : (1 - η) ^ 2 * (Q_t_cell t y - Q_cell y) ^ 2 / (η * poissonPmf c y) =
            (1 - η) ^ 2 / η * ((Q_t_cell t y - Q_cell y) ^ 2 / poissonPmf c y) := by
          have hne1 : η ≠ 0 := hη0.ne'
          have hne2 : poissonPmf c y ≠ 0 := (poissonPmf_pos hc y).ne'
          field_simp
        linarith
      have hRt_chi_sum : Summable (fun y : ℕ =>
          (((1 - η) * Q_t_cell t y + η * poissonPmf c y) - R_tilt y) ^ 2 / R_tilt y) :=
        Summable.of_nonneg_of_le (fun y => div_nonneg (sq_nonneg _) (hR_pos y).le) hRt_chi_le
          (hchi_sum.mul_left _)
      have hRt_rel_sum : Summable (fun y : ℕ =>
          relativeTerm ((1 - η) * Q_t_cell t y + η * poissonPmf c y) (R_tilt y)) :=
        Summable.of_nonneg_of_le
          (fun y => relativeTerm_nonneg (by nlinarith [hQt_nn t y, poissonPmf_pos hc y]) (hR_pos y))
          (fun y => relativeTerm_le_chi2Term (by nlinarith [hQt_nn t y, poissonPmf_pos hc y]) (hR_pos y))
          hRt_chi_sum
      refine ⟨hRt_rel_sum, ?_⟩
      calc countableRelativeEntropy (fun y => (1 - η) * Q_t_cell t y + η * poissonPmf c y) R_tilt
          ≤ ∑' y : ℕ, (((1 - η) * Q_t_cell t y + η * poissonPmf c y) - R_tilt y) ^ 2 / R_tilt y :=
            countableRelativeEntropy_le_chi2
              (fun y => by nlinarith [hQt_nn t y, poissonPmf_pos hc y]) hR_pos hRt_chi_sum
        _ ≤ ∑' y : ℕ, ((1 - η) ^ 2 / η) * ((Q_t_cell t y - Q_cell y) ^ 2 / poissonPmf c y) :=
            hRt_chi_sum.tsum_le_tsum hRt_chi_le (hchi_sum.mul_left _)
        _ = ((1 - η) ^ 2 / η) * ∑' y : ℕ, (Q_t_cell t y - Q_cell y) ^ 2 / poissonPmf c y :=
            tsum_mul_left
        _ ≤ ((1 - η) ^ 2 / η) * (4 * θ ^ m / (1 - θ)) :=
            mul_le_mul_of_nonneg_left hchi_le (by positivity)
    -- Apply `tilted_KL_le` for each `t`, then average over `t` with `lam t`
    have hD_R_bound : ∀ t : Fin K,
        Summable (fun y => relativeTerm (Q_t_cell t y) (R_tilt y)) ∧
        countableRelativeEntropy (Q_t_cell t) R_tilt ≤
          (4 * (1 - η) / (1 - θ)) * η + binEntropyNats η / (1 - η) := by
      intro t
      have htilted := tilted_KL_le (hQt_nn t) (hQt_hasSum t) (poissonPmf_pos hc)
        (poissonPmf_hasSum_one hc.le) hR_pos hη0 (by linarith) (hRt_bound t).1
      have h1η : 0 < 1 - η := by linarith
      have hs_QtR : Summable (fun y => relativeTerm (Q_t_cell t y) (R_tilt y)) := by
        have hRHS_sum : Summable (fun y =>
            relativeTerm ((1 - η) * Q_t_cell t y + η * poissonPmf c y) (R_tilt y) +
            (-(1 - η) * Real.log (1 - η) * Q_t_cell t y - η * Real.log η * poissonPmf c y)) :=
          (hRt_bound t).1.add (((hQt_hasSum t).summable.mul_left _).sub
            ((poissonPmf_hasSum_one hc.le).summable.mul_left _))
        have hmul_sum : Summable (fun y => (1 - η) * relativeTerm (Q_t_cell t y) (R_tilt y)) :=
          Summable.of_nonneg_of_le
            (fun y => mul_nonneg h1η.le (relativeTerm_nonneg (hQt_nn t y) (hR_pos y)))
            (fun y => by
              have h := tilted_relativeTerm_le (hQt_nn t y) (poissonPmf_pos hc y) (hR_pos y) hη0 (by linarith)
              have h2 : 0 ≤ η * relativeTerm (poissonPmf c y) (R_tilt y) :=
                mul_nonneg hη0.le (relativeTerm_nonneg (poissonPmf_pos hc y).le (hR_pos y))
              linarith)
            hRHS_sum
        simpa [inv_mul_cancel_left₀ h1η.ne'] using hmul_sum.mul_left (1 - η)⁻¹
      refine ⟨hs_QtR, ?_⟩
      have hcomb : (1 - η) * countableRelativeEntropy (Q_t_cell t) R_tilt ≤
          (1 - η) ^ 2 / η * (4 * θ ^ m / (1 - θ)) + binEntropyNats η :=
        htilted.trans (add_le_add_left (hRt_bound t).2 _)
      rw [← mul_le_mul_iff_right₀ h1η]
      have hcalc : (1 - η) * ((4 * (1 - η) / (1 - θ)) * η + binEntropyNats η / (1 - η)) =
          (1 - η) ^ 2 / η * (4 * θ ^ m / (1 - θ)) + binEntropyNats η := by
        rw [← hη_sq]
        have hne1 : 1 - η ≠ 0 := h1η.ne'
        have hne2 : η ≠ 0 := hη0.ne'
        have hne3 : 1 - θ ≠ 0 := by linarith
        field_simp
      linarith
    -- Now use `sum_relativeTerm_le_of_mix` pointwise in `y` to compare `Q_cell` with `R_tilt`!
    have hQcell_eq_mix : ∀ y : ℕ, Q_cell y = ∑ t : Fin K, lam t * Q_t_cell t y := by
      intro y; dsimp [Q_cell, Q_t_cell]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hq_rec j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hsum_R : Summable (fun y : ℕ => ∑ t : Fin K, lam t * relativeTerm (Q_t_cell t y) (R_tilt y)) :=
      summable_sum fun t _ => (hD_R_bound t).1.mul_left (lam t)
    have hle_pt : ∀ y : ℕ,
        ∑ t : Fin K, lam t * relativeTerm (Q_t_cell t y) (Q_cell y) ≤
        ∑ t : Fin K, lam t * relativeTerm (Q_t_cell t y) (R_tilt y) := fun y => by
      have h := sum_relativeTerm_le_of_mix hlam_nn hlam_sum (fun t => hQt_nn t y) (hR_pos y)
      simpa [← hQcell_eq_mix y] using h
    have hnn_pt : ∀ t : Fin K, ∀ y : ℕ, 0 ≤ lam t * relativeTerm (Q_t_cell t y) (Q_cell y) := by
      intro t y
      rcases (hQcell_nn y).eq_or_lt with hq0 | hqpos
      · rcases (hlam_nn t).eq_or_lt with hl0 | hlpos
        · simp [← hl0]
        · have hqt0 : Q_t_cell t y = 0 := by
            have hle := Finset.single_le_sum (f := fun s => lam s * Q_t_cell s y)
              (fun s _ => mul_nonneg (hlam_nn s) (hQt_nn s y)) (Finset.mem_univ t)
            rw [← hQcell_eq_mix y, ← hq0] at hle
            nlinarith [hQt_nn t y]
          rw [hqt0, ← hq0]; unfold relativeTerm; simp
      · exact mul_nonneg (hlam_nn t) (relativeTerm_nonneg (hQt_nn t y) hqpos)
    have hsum_Qcell : ∀ t : Fin K, Summable (fun y : ℕ => lam t * relativeTerm (Q_t_cell t y) (Q_cell y)) := by
      intro t
      refine Summable.of_nonneg_of_le (hnn_pt t) (fun y => ?_) hsum_R
      exact (Finset.single_le_sum (f := fun s => lam s * relativeTerm (Q_t_cell s y) (Q_cell y))
        (fun s _ => hnn_pt s y) (Finset.mem_univ t)).trans (hle_pt y)
    have htsum_le : ∑ t : Fin K, lam t * countableRelativeEntropy (Q_t_cell t) Q_cell ≤
        ∑ t : Fin K, lam t * countableRelativeEntropy (Q_t_cell t) R_tilt := by
      unfold countableRelativeEntropy
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun t _ => hsum_Qcell t),
        ← Summable.tsum_finsetSum (fun t _ => (hD_R_bound t).1.mul_left (lam t))]
      exact (summable_sum fun t _ => hsum_Qcell t).tsum_le_tsum hle_pt hsum_R
    have havg_R : ∑ t : Fin K, lam t * countableRelativeEntropy (Q_t_cell t) R_tilt ≤
        (4 * (1 - η) / (1 - θ)) * η + binEntropyNats η / (1 - η) := by
      calc ∑ t : Fin K, lam t * countableRelativeEntropy (Q_t_cell t) R_tilt
          ≤ ∑ t : Fin K, lam t * ((4 * (1 - η) / (1 - θ)) * η + binEntropyNats η / (1 - η)) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hD_R_bound t).2 (hlam_nn t)
        _ = (4 * (1 - η) / (1 - θ)) * η + binEntropyNats η / (1 - η) := by
            rw [← Finset.sum_mul, hlam_sum, one_mul]
    exact htsum_le.trans (havg_R.trans (compression_const_le hθ0 hθ4 hη0 hη4))
  -- Step 2: Connect global mixture MI loss to cellwise KL via `countableMI_sub_avg_eq_avg_KL`
  -- Note: `mixLaw (w_t t) p = R_rest + W * Q_t_cell t` and `mixLaw w p = R_rest + W * Q_cell`
  let u_glob : Fin n → ℝ := fun i => pts i + lam₀
  have hu_glob : ∀ i, 0 ≤ u_glob i := fun i => add_nonneg (hpts i) hlam₀
  let p_rows := poissonRows u_glob hu_glob
  let R_rest : ℕ → ℝ := fun y => ∑ i ∈ Finset.univ \ S_cell, w.pmf i * poissonPmf (u_glob i) y
  have hR_rest_nn : ∀ y, 0 ≤ R_rest y := fun y =>
    Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (poissonPmf_nonneg (hu_glob i) y)
  have hmix_w_eq : ∀ y : ℕ, (mixLaw w p_rows).pmf y = R_rest y + W * Q_cell y := by
    intro y
    have h1 : (mixLaw w p_rows).pmf y = ∑ i : Fin n, w.pmf i * poissonPmf (u_glob i) y := by
      simp [mixLaw, p_rows, poissonRows, poissonLaw, poissonPmf_eq_poissonTrans_zero]
    rw [h1]
    have hsplit := (Finset.sum_add_sum_compl S_cell (fun i => w.pmf i * poissonPmf (u_glob i) y)).symm
    have hcompl : (S_cellᶜ : Finset (Fin n)) = Finset.univ \ S_cell := by ext i; simp
    rw [hcompl] at hsplit
    rw [hsplit, add_comm]
    congr 1
    dsimp [Q_cell, p_cell, u_cell]
    rw [Finset.mul_sum]
    have hcongr : ∑ j : Fin S_pos.card, W * (w.pmf (e j).1 / W * poissonPmf (pts (e j).1 + lam₀) y) =
        ∑ x : S_pos, w.pmf x.1 * poissonPmf (u_glob x.1) y := by
      rw [← Equiv.sum_comp e (fun x : S_pos => w.pmf x.1 * poissonPmf (u_glob x.1) y)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u_glob]
      rw [← mul_assoc, mul_div_cancel₀ _ hW_pos.ne']
    rw [hcongr, Finset.sum_coe_sort S_pos (fun i => w.pmf i * poissonPmf (u_glob i) y)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S_cell) fun i hi hni => ?_
    simp only [S_pos, Finset.mem_filter, not_and, not_not] at hni
    rw [hni hi, zero_mul]
  have hmix_wt_eq : ∀ t : Fin K, ∀ y : ℕ, (mixLaw (w_t t) p_rows).pmf y = R_rest y + W * Q_t_cell t y := by
    intro t y
    have h1 : (mixLaw (w_t t) p_rows).pmf y = ∑ i : Fin n, (w_t t).pmf i * poissonPmf (u_glob i) y := by
      simp [mixLaw, p_rows, poissonRows, poissonLaw, poissonPmf_eq_poissonTrans_zero]
    rw [h1]
    have hsplit := (Finset.sum_add_sum_compl S_cell (fun i => (w_t t).pmf i * poissonPmf (u_glob i) y)).symm
    have hcompl : (S_cellᶜ : Finset (Fin n)) = Finset.univ \ S_cell := by ext i; simp
    rw [hcompl] at hsplit
    rw [hsplit, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hniC : i ∉ S_cell := (Finset.mem_sdiff.mp hi).2
      have hniP : i ∉ S_pos := fun hp => hniC (Finset.mem_filter.mp hp).1
      simp [w_t, w_glob_pmf, hniP, hniC]
    · dsimp [Q_t_cell, u_cell]
      rw [Finset.mul_sum]
      have hsub : ∑ i ∈ S_cell, (w_t t).pmf i * poissonPmf (u_glob i) y =
          ∑ i ∈ S_pos, (w_t t).pmf i * poissonPmf (u_glob i) y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ S_cell) fun i hi hni => ?_
        simp [w_t, w_glob_pmf, hni, hi]
      rw [hsub, ← Finset.sum_coe_sort S_pos (fun i => (w_t t).pmf i * poissonPmf (u_glob i) y), ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [w_t, w_glob_pmf, (e j).2, u_glob, mul_assoc]
  -- Contraction: for every `t` with `lam t > 0` (in fact all `t`),
  -- `D(mixLaw (w_t t) p_rows ‖ mixLaw w p_rows) ≤ W * D(Q_t_cell t ‖ Q_cell)`!
  -- Wait: what if `Q_cell y = 0` for some `y`? That only happens if every atom in `S_pos` has `u_cell j = 0`,
  -- in which case `Q_t_cell t y = 0 = Q_cell y` for all `y ≥ 1` and `Q_t_cell t 0 = 1 = Q_cell 0`,
  -- so `Q_t_cell t = Q_cell` identically and `D(mixLaw (w_t t) p_rows ‖ mixLaw w p_rows) = 0`!
  have hKL_contract : ∀ t : Fin K,
      countableRelativeEntropy (mixLaw (w_t t) p_rows).pmf (mixLaw w p_rows).pmf ≤
        W * countableRelativeEntropy (Q_t_cell t) Q_cell := by
    intro t
    by_cases hcell_pos : ∃ j : Fin S_pos.card, 0 < u_cell j
    · obtain ⟨j₀, hj₀⟩ := hcell_pos
      have hQcell_pos : ∀ y : ℕ, 0 < Q_cell y := fun y => by
        have hpos_j0 : 0 < p_cell j₀ * poissonPmf (u_cell j₀) y := by
          have hw0 : 0 < w.pmf (e j₀).1 := lt_of_le_of_ne (w.nonneg _) (Ne.symm (Finset.mem_filter.mp (e j₀).2).2)
          exact mul_pos (div_pos hw0 hW_pos) (poissonPmf_pos hj₀ y)
        exact lt_of_lt_of_le hpos_j0
          (Finset.single_le_sum (f := fun j => p_cell j * poissonPmf (u_cell j) y)
            (fun j _ => mul_nonneg (hp_nn j) (poissonPmf_nonneg (add_nonneg (hpts _) hlam₀) y))
            (Finset.mem_univ j₀))
      -- Summability of `relativeTerm (Q_t_cell t y) (Q_cell y)` when `lam t > 0`?
      -- Actually, even without `lam t > 0`: `Q_cell y ≥ p_cell j₀ * p_{u_j0}(y)` has a single Poisson minorant,
      -- so `D(Q_t_cell t ‖ Q_cell)` is summable! Even simpler: we only need the bound inside `∑ t, lam t * ...`,
      -- or directly note `relativeTerm (R_rest y + W * Q_t_cell t y) (R_rest y + W * Q_cell y) ≤ W * relativeTerm (Q_t_cell t y) (Q_cell y)`.
      -- Let's prove `Summable (fun y => relativeTerm (Q_t_cell t y) (Q_cell y))` directly via `Q_cell y ≥ p_cell j₀ * p_{u_j0}(y)`!
      have hsum_cell : Summable (fun y => relativeTerm (Q_t_cell t y) (Q_cell y)) := by
        let w_qt : ProbDist (Fin S_pos.card) := { pmf := q t, nonneg := hq_nn t, sum_one := hq_sum t }
        let w_qcell : ProbDist (Fin S_pos.card) := { pmf := p_cell, nonneg := hp_nn, sum_one := hp_sum }
        let p_cell_rows := poissonRows u_cell (fun j => add_nonneg (hpts (e j).1) hlam₀)
        let hqt_law : CountableLaw := mixLaw w_qt p_cell_rows
        let hqcell_law : CountableLaw := mixLaw w_qcell p_cell_rows
        have hp0 : 0 < w_qcell.pmf j₀ := div_pos
          (lt_of_le_of_ne (w.nonneg _) (Ne.symm (Finset.mem_filter.mp (e j₀).2).2)) hW_pos
        have hlog_Qcell : ∀ j : Fin S_pos.card,
            Summable (fun y : ℕ => poissonPmf (u_cell j) y * Real.log (hqcell_law.pmf y)) := by
          intro j
          simpa [poissonPmf_eq_poissonTrans_zero, hqcell_law, p_cell_rows] using
            poissonOutput_crossEntropy_summable u_cell (fun k => add_nonneg (hpts (e k).1) hlam₀)
              w_qcell j₀ hp0 hj₀ (add_nonneg (hpts (e j).1) hlam₀)
        have hq1 : ∀ y : ℕ, hqt_law.pmf y = Q_t_cell t y := fun y => by
          simp [hqt_law, w_qt, p_cell_rows, mixLaw, poissonRows, poissonLaw, Q_t_cell, poissonPmf_eq_poissonTrans_zero]
        have hq2 : ∀ y : ℕ, hqcell_law.pmf y = Q_cell y := fun y => by
          simp [hqcell_law, w_qcell, p_cell_rows, mixLaw, poissonRows, poissonLaw, Q_cell, poissonPmf_eq_poissonTrans_zero]
        have hlog_mix : Summable (fun y : ℕ => hqt_law.pmf y * Real.log (hqcell_law.pmf y)) := by
          have heq : ∀ y : ℕ, hqt_law.pmf y * Real.log (hqcell_law.pmf y) =
              ∑ j : Fin S_pos.card, q t j * (poissonPmf (u_cell j) y * Real.log (hqcell_law.pmf y)) := by
            intro y
            rw [hq1 y]; dsimp [Q_t_cell]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [heq]
          exact summable_sum fun j _ => (hlog_Qcell j).mul_left (q t j)
        have hs := relativeTerm_summable hqt_law hqcell_law hlog_mix
        exact hs.congr fun y => by rw [hq1 y, hq2 y]
      have hcongr : countableRelativeEntropy (mixLaw (w_t t) p_rows).pmf (mixLaw w p_rows).pmf =
          countableRelativeEntropy (fun y => R_rest y + W * Q_t_cell t y) (fun y => R_rest y + W * Q_cell y) := by
        unfold countableRelativeEntropy
        congr 1; ext y; rw [hmix_wt_eq t y, hmix_w_eq y]
      rw [hcongr]
      exact countableRelativeEntropy_add_mul_le hR_rest_nn hW_pos (hQt_nn t) hQcell_pos hsum_cell
    · -- All atoms in `S_pos` have `u_cell j = 0`, so `Q_t_cell t = Q_cell` identically!
      push_neg at hcell_pos
      have hu0 : ∀ j : Fin S_pos.card, u_cell j = 0 := fun j =>
        le_antisymm (hcell_pos j) (add_nonneg (hpts (e j).1) hlam₀)
      have hQeq : ∀ y : ℕ, Q_t_cell t y = Q_cell y := fun y => by
        dsimp [Q_t_cell, Q_cell]
        simp_rw [hu0, ← Finset.sum_mul, hq_sum t, hp_sum]
      have hmix_eq : (mixLaw (w_t t) p_rows).pmf = (mixLaw w p_rows).pmf := by
        ext y; rw [hmix_wt_eq t y, hmix_w_eq y, hQeq y]
      rw [hmix_eq]
      have h0 : countableRelativeEntropy (mixLaw w p_rows).pmf (mixLaw w p_rows).pmf = 0 := by
        unfold countableRelativeEntropy relativeTerm; simp
      rw [h0]
      exact mul_nonneg hW_pos.le (tsum_nonneg fun y => by
        rw [hQeq y]; unfold relativeTerm; simp)
  -- Step 3: Average MI loss is `≤ W * 8 η (1 + log(1/η))`, so some `t₀` achieves it!
  have havg_MI : countableMI w p_rows - ∑ t : Fin K, lam t * countableMI (w_t t) p_rows ≤
      W * (8 * η * (1 + Real.log (1 / η))) := by
    rw [countableMI_sub_avg_eq_avg_KL hu_glob w lam hlam_nn hlam_sum w_t hmix hpos_atom]
    calc ∑ t : Fin K, lam t * countableRelativeEntropy (mixLaw (w_t t) p_rows).pmf (mixLaw w p_rows).pmf
        ≤ ∑ t : Fin K, lam t * (W * countableRelativeEntropy (Q_t_cell t) Q_cell) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hKL_contract t) (hlam_nn t)
      _ = W * ∑ t : Fin K, lam t * countableRelativeEntropy (Q_t_cell t) Q_cell := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ W * (8 * η * (1 + Real.log (1 / η))) :=
          mul_le_mul_of_nonneg_left hcell_kl_avg hW_pos.le
  -- Pick `t₀ : Fin K` achieving `countableMI w p_rows - countableMI (w_t t₀) p_rows ≤ W * 8 η (1 + log(1/η))`
  have hex_t0 : ∃ t₀ : Fin K,
      countableMI w p_rows - countableMI (w_t t₀) p_rows ≤ W * (8 * η * (1 + Real.log (1 / η))) := by
    by_contra hall
    push_neg at hall
    have hgt : W * (8 * η * (1 + Real.log (1 / η))) <
        ∑ t : Fin K, lam t * (countableMI w p_rows - countableMI (w_t t) p_rows) := by
      have hK_pos : ∃ t : Fin K, 0 < lam t := by
        by_contra h0; push_neg at h0
        have : ∑ t : Fin K, lam t ≤ 0 := Finset.sum_nonpos fun t _ => h0 t
        linarith
      obtain ⟨t₁, ht₁⟩ := hK_pos
      have h1 : ∑ t : Fin K, lam t * (W * (8 * η * (1 + Real.log (1 / η)))) <
          ∑ t : Fin K, lam t * (countableMI w p_rows - countableMI (w_t t) p_rows) :=
        Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (hall t).le (hlam_nn t))
          ⟨t₁, Finset.mem_univ t₁, mul_lt_mul_of_pos_left (hall t₁) ht₁⟩
      rw [← Finset.sum_mul, hlam_sum, one_mul] at h1
      exact h1
    have hlhs : ∑ t : Fin K, lam t * (countableMI w p_rows - countableMI (w_t t) p_rows) =
        countableMI w p_rows - ∑ t : Fin K, lam t * countableMI (w_t t) p_rows := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
    linarith
  obtain ⟨t₀, ht₀⟩ := hex_t0
  refine ⟨w_t t₀, ?_, ?_, ?_, ?_, ?_⟩
  · -- Unchanged outside `S_cell`
    intro i hi
    have hniP : i ∉ S_pos := fun hp => hi (Finset.mem_filter.mp hp).1
    simp [w_t, w_glob_pmf, hniP, hi]
  · -- Support inclusion: `w.pmf i = 0 → (w_t t₀).pmf i = 0`
    intro i hi0
    have hniP : i ∉ S_pos := fun hp => (Finset.mem_filter.mp hp).2 hi0
    dsimp [w_t, w_glob_pmf]
    rw [dif_neg hniP]
    split_ifs
    · rfl
    · exact hi0
  · -- At most `m` nonzero weights in `S_cell`
    have hcard_le : (S_cell.filter (fun i => (w_t t₀).pmf i ≠ 0)).card ≤
        (Finset.univ.filter (fun j : Fin S_pos.card => q t₀ j ≠ 0)).card := by
      refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ S_pos then e.symm ⟨i, hi⟩ else ⟨0, by
        have : 0 < S_pos.card := by
          by_contra h0
          have hempty : S_pos = ∅ := Finset.card_eq_zero.mp (by omega)
          have hW_eq0 : W = 0 := Finset.sum_eq_zero fun x hx => by
            by_contra hne; exact (by simp [hempty] : x ∉ S_pos) (Finset.mem_filter.mpr ⟨hx, hne⟩)
          linarith
        exact this⟩) ?_ ?_
      · intro i hi
        have hiC : i ∈ S_cell := (Finset.mem_filter.mp hi).1
        have hne : (w_t t₀).pmf i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hiP : i ∈ S_pos := by
          by_contra hniP
          exact hne (by simp [w_t, w_glob_pmf, hniP, hiC])
        simp only [hiP, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hq0
        exact hne (by simp [w_t, w_glob_pmf, hiP, hq0])
      · intro i₁ hi₁ i₂ hi₂ heq
        have hi₁C : i₁ ∈ S_cell := (Finset.mem_filter.mp hi₁).1
        have hi₂C : i₂ ∈ S_cell := (Finset.mem_filter.mp hi₂).1
        have hi₁P : i₁ ∈ S_pos := by
          by_contra hniP; exact (Finset.mem_filter.mp hi₁).2 (by simp [w_t, w_glob_pmf, hniP, hi₁C])
        have hi₂P : i₂ ∈ S_pos := by
          by_contra hniP; exact (Finset.mem_filter.mp hi₂).2 (by simp [w_t, w_glob_pmf, hniP, hi₂C])
        simp only [hi₁P, hi₂P, ↓reduceDIte] at heq
        exact congr_arg Subtype.val (e.symm.injective heq)
    exact hcard_le.trans (hq_card t₀)
  · -- Exact mean preservation (from moment `r = 1 < 2 ≤ m`)
    have hmom1 := hq_mom t₀ 1 (by omega)
    simp only [pow_one] at hmom1
    have hmean_u : ∑ i : Fin n, (w_t t₀).pmf i * u_glob i = ∑ i : Fin n, w.pmf i * u_glob i := by
      have hsplit1 := (Finset.sum_add_sum_compl S_cell (fun i => (w_t t₀).pmf i * u_glob i)).symm
      have hsplit2 := (Finset.sum_add_sum_compl S_cell (fun i => w.pmf i * u_glob i)).symm
      rw [hsplit1, hsplit2]
      congr 1
      · have h1 : ∑ i ∈ S_cell, (w_t t₀).pmf i * u_glob i = W * ∑ j : Fin S_pos.card, q t₀ j * u_cell j := by
          have hsub : ∑ i ∈ S_cell, (w_t t₀).pmf i * u_glob i = ∑ i ∈ S_pos, (w_t t₀).pmf i * u_glob i := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ S_cell) fun i hi hni => by
              simp [w_t, w_glob_pmf, hni, hi]
          rw [hsub, ← Finset.sum_coe_sort S_pos (fun i => (w_t t₀).pmf i * u_glob i), ← Equiv.sum_comp e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [w_t, w_glob_pmf, (e j).2, u_cell, u_glob, mul_assoc]
        have h2 : ∑ i ∈ S_cell, w.pmf i * u_glob i = W * ∑ j : Fin S_pos.card, p_cell j * u_cell j := by
          have hsub : ∑ i ∈ S_cell, w.pmf i * u_glob i = ∑ i ∈ S_pos, w.pmf i * u_glob i := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ S_cell) fun i hi hni => by
              simp only [S_pos, Finset.mem_filter, not_and, not_not] at hni
              rw [hni hi, zero_mul]
          rw [hsub, ← Finset.sum_coe_sort S_pos (fun i => w.pmf i * u_glob i), ← Equiv.sum_comp e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            dsimp [p_cell, u_cell, u_glob]
            rw [← mul_assoc, mul_div_cancel₀ _ hW_pos.ne']
        rw [h1, h2, hmom1]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hniC : i ∉ S_cell := Finset.mem_compl.mp hi
        have hniP : i ∉ S_pos := fun hp => hniC (Finset.mem_filter.mp hp).1
        simp [w_t, w_glob_pmf, hniP, hniC]
    have hshift1 : ∑ i : Fin n, (w_t t₀).pmf i * u_glob i =
        (∑ i : Fin n, (w_t t₀).pmf i * pts i) + lam₀ := by
      simp only [u_glob, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (w_t t₀).sum_one, one_mul]
    have hshift2 : ∑ i : Fin n, w.pmf i * u_glob i =
        (∑ i : Fin n, w.pmf i * pts i) + lam₀ := by
      simp only [u_glob, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w.sum_one, one_mul]
    linarith
  · -- Mutual information loss bound
    rw [dtpcMINats_eq_countableMI hlam₀ pts hpts w, dtpcMINats_eq_countableMI hlam₀ pts hpts (w_t t₀)]
    exact ht₀

/-! ### Part 4: Global Multi-Cell Assembly (Proposition 1) -/

/-- **Proposition 1 (Global Localized Moment Compression, eq. (18)):**
    For any `A > 0`, `λ₀ ≥ 0`, `S = 2(√(A+λ₀) - √λ₀)`, finite prior `(pts, w)` on `[0, A]`,
    and integers `m ≥ 2`, `J ≥ 1` with `θ = e S^2 / (m J^2) ≤ 1/4` and `η = θ^(m/2)`,
    there exists a prior `w'` on the same atoms supported on at most `m * J` atoms of `supp(w)`,
    with the exact same mean as `w`, such that
    `dtpcMINats λ₀ pts w - dtpcMINats λ₀ pts w' ≤ 8 η (1 + log(1 / η))`. -/
theorem proposition1_moment_compression {n m J : ℕ} (hm : 2 ≤ m) (hJ : 1 ≤ J)
    {lam₀ A : ℝ} (hlam₀ : 0 ≤ lam₀) (hA : 0 < A)
    (pts : Fin n → ℝ) (hpts0 : ∀ i, 0 ≤ pts i) (hptsA : ∀ i, pts i ≤ A)
    (w : ProbDist (Fin n))
    (hθ4 : Real.exp 1 * (rootCoord (A + lam₀) - rootCoord lam₀) ^ 2 / ((m : ℝ) * (J : ℝ) ^ 2) ≤ 1 / 4) :
    let S := rootCoord (A + lam₀) - rootCoord lam₀
    let θ := Real.exp 1 * S ^ 2 / ((m : ℝ) * (J : ℝ) ^ 2)
    let η := θ ^ ((m : ℝ) / 2)
    ∃ w' : ProbDist (Fin n),
      (∀ i, w.pmf i = 0 → w'.pmf i = 0) ∧
      (Finset.univ.filter (fun i => w'.pmf i ≠ 0)).card ≤ m * J ∧
      (∑ i : Fin n, w'.pmf i * pts i = ∑ i : Fin n, w.pmf i * pts i) ∧
      dtpcMINats lam₀ pts w - dtpcMINats lam₀ pts w' ≤ 8 * η * (1 + Real.log (1 / η)) := by
  intro S θ η
  have hS_pos : 0 < S := by
    dsimp [S, rootCoord]
    have hlt : Real.sqrt lam₀ < Real.sqrt (A + lam₀) :=
      Real.sqrt_lt_sqrt hlam₀ (by linarith)
    linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < S / (J : ℝ) := div_pos hS_pos hJ_pos
  have hθ_eq : Real.exp 1 * (S / (J : ℝ)) ^ 2 / (m : ℝ) = θ := by
    dsimp [θ]; rw [div_pow]; field_simp
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hη0 : 0 < η := Real.rpow_pos_of_pos hθ0 _
  have hη4 : η ≤ 1 / 4 := by
    dsimp [η]
    have h1 : (1 : ℝ) ≤ (m : ℝ) / 2 := by
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc θ ^ ((m : ℝ) / 2) ≤ θ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hθ0 (by linarith) h1
      _ = θ := Real.rpow_one θ
      _ ≤ 1 / 4 := hθ4
  have hloss_nn : 0 ≤ 8 * η * (1 + Real.log (1 / η)) := by
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη0).mpr (by linarith))
    positivity
  -- Handle degenerate case where every positive-weight atom has `pts i + lam₀ = 0`
  by_cases hpos_atom : ∃ i : Fin n, 0 < w.pmf i ∧ 0 < pts i + lam₀
  · -- Non-degenerate case: partition `Fin n` into `J` root-coordinate cells
    let cellOf : Fin n → ℕ := fun i =>
      min (J - 1) (Nat.floor ((rootCoord (pts i + lam₀) - rootCoord lam₀) / (S / (J : ℝ))))
    have hcellOf_lt : ∀ i : Fin n, cellOf i < J := fun i => by
      dsimp [cellOf]; omega
    let cellSet : ℕ → Finset (Fin n) := fun j => Finset.univ.filter (fun i => cellOf i = j)
    have hcell_bounds : ∀ j < J, ∀ i ∈ cellSet j,
        (rootCoord lam₀ + (j : ℝ) * (S / (J : ℝ))) ^ 2 / 4 ≤ pts i + lam₀ ∧
        pts i + lam₀ ≤ (rootCoord lam₀ + ((j : ℝ) + 1) * (S / (J : ℝ))) ^ 2 / 4 := by
      intro j hj i hi
      have hci : cellOf i = j := (Finset.mem_filter.mp hi).2
      have hru_lo : rootCoord lam₀ ≤ rootCoord (pts i + lam₀) := by
        unfold rootCoord
        linarith [Real.sqrt_le_sqrt (show lam₀ ≤ pts i + lam₀ by linarith [hpts0 i])]
      have hru_hi : rootCoord (pts i + lam₀) ≤ rootCoord (A + lam₀) := by
        unfold rootCoord
        linarith [Real.sqrt_le_sqrt (show pts i + lam₀ ≤ A + lam₀ by linarith [hptsA i])]
      have hratio_nn : 0 ≤ (rootCoord (pts i + lam₀) - rootCoord lam₀) / (S / (J : ℝ)) :=
        div_nonneg (sub_nonneg.mpr hru_lo) hD_pos.le
      have hratio_le : (rootCoord (pts i + lam₀) - rootCoord lam₀) / (S / (J : ℝ)) ≤ (J : ℝ) := by
        rw [div_le_iff₀ hD_pos]
        have hcalc : (J : ℝ) * (S / (J : ℝ)) = S := mul_div_cancel₀ S hJ_pos.ne'
        rw [hcalc]; dsimp [S]; linarith
      have hr_lo : rootCoord lam₀ + (j : ℝ) * (S / (J : ℝ)) ≤ rootCoord (pts i + lam₀) := by
        have hle_fl : (j : ℝ) ≤ (Nat.floor ((rootCoord (pts i + lam₀) - rootCoord lam₀) / (S / (J : ℝ))) : ℝ) := by
          have : j ≤ Nat.floor ((rootCoord (pts i + lam₀) - rootCoord lam₀) / (S / (J : ℝ))) := by
            rw [← hci]; exact Nat.min_le_right _ _
          exact_mod_cast this
        have hfl := Nat.floor_le hratio_nn
        have h1 : (j : ℝ) ≤ (rootCoord (pts i + lam₀) - rootCoord lam₀) / (S / (J : ℝ)) := hle_fl.trans hfl
        have h2 := (le_div_iff₀ hD_pos).mp h1
        linarith
      have hr_hi : rootCoord (pts i + lam₀) ≤ rootCoord lam₀ + ((j : ℝ) + 1) * (S / (J : ℝ)) := by
        by_cases hlast : j = J - 1
        · have hj1 : ((j : ℝ) + 1) = (J : ℝ) := by
            rw [hlast]; rw [Nat.cast_sub hJ]; simp
          rw [hj1, mul_div_cancel₀ S hJ_pos.ne']
          dsimp [S]; linarith
        · have hlt_fl : Nat.floor ((rootCoord (pts i + lam₀) - rootCoord lam₀) / (S / (J : ℝ))) = j := by
            dsimp [cellOf] at hci
            omega
          have hlt := Nat.lt_floor_add_one ((rootCoord (pts i + lam₀) - rootCoord lam₀) / (S / (J : ℝ)))
          rw [hlt_fl] at hlt
          have h2 := (div_lt_iff₀ hD_pos).mp hlt
          linarith
      have hr_nn : 0 ≤ rootCoord lam₀ + (j : ℝ) * (S / (J : ℝ)) := by
        have : 0 ≤ rootCoord lam₀ := by unfold rootCoord; positivity
        positivity
      have hu_nn : 0 ≤ pts i + lam₀ := add_nonneg (hpts0 i) hlam₀
      have hsq_u : rootCoord (pts i + lam₀) ^ 2 / 4 = pts i + lam₀ := by
        unfold rootCoord; rw [mul_pow, Real.sq_sqrt hu_nn]; ring
      constructor
      · rw [← hsq_u]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_nn hr_lo 2) (by norm_num)
      · rw [← hsq_u]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold rootCoord; positivity) hr_hi 2) (by norm_num)
    -- Induction on `k ≤ J`: compress cells `0, ..., k - 1`
    have hind : ∀ k : ℕ, k ≤ J →
        ∃ w_k : ProbDist (Fin n),
          (∀ j, k ≤ j → j < J → ∀ i ∈ cellSet j, w_k.pmf i = w.pmf i) ∧
          (∀ i, w.pmf i = 0 → w_k.pmf i = 0) ∧
          (∀ j < k, ((cellSet j).filter (fun i => w_k.pmf i ≠ 0)).card ≤ m) ∧
          (∑ i : Fin n, w_k.pmf i * pts i = ∑ i : Fin n, w.pmf i * pts i) ∧
          dtpcMINats lam₀ pts w - dtpcMINats lam₀ pts w_k ≤
            (∑ j ∈ Finset.range k, ∑ i ∈ cellSet j, w.pmf i) * (8 * η * (1 + Real.log (1 / η))) := by
      intro k hk
      induction k with
      | zero =>
        exact ⟨w, fun _ _ _ _ _ => rfl, fun _ h => h, fun _ h => by omega, rfl, by simp⟩
      | succ k ih =>
        obtain ⟨w_k, hwk_rest, hwk_supp, hwk_card, hwk_mean, hwk_mi⟩ := ih (by omega)
        -- Positive-intensity atom invariant: `∑ w_k.pmf i * (pts i + lam₀) = ∑ w.pmf i * (pts i + lam₀) > 0`
        have hpos_wk : ∃ i : Fin n, 0 < w_k.pmf i ∧ 0 < pts i + lam₀ := by
          obtain ⟨i₀, hi₀w, hi₀u⟩ := hpos_atom
          have hsum_pos : 0 < ∑ i : Fin n, w.pmf i * (pts i + lam₀) :=
            Finset.sum_pos' (fun i _ => mul_nonneg (w.nonneg i) (add_nonneg (hpts0 i) hlam₀))
              ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀w hi₀u⟩
          have hsum_eq : ∑ i : Fin n, w_k.pmf i * (pts i + lam₀) =
              ∑ i : Fin n, w.pmf i * (pts i + lam₀) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w_k.sum_one, w.sum_one]
            linarith [hwk_mean]
          rw [← hsum_eq] at hsum_pos
          by_contra hnone
          push_neg at hnone
          have hle0 : ∑ i : Fin n, w_k.pmf i * (pts i + lam₀) ≤ 0 := by
            refine Finset.sum_nonpos fun i _ => ?_
            rcases (w_k.nonneg i).eq_or_lt with h0 | hpos
            · simp [← h0]
            · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (hnone i hpos)
          linarith
        let a_k : ℝ := (rootCoord lam₀ + (k : ℝ) * (S / (J : ℝ))) ^ 2 / 4
        let c_k : ℝ := (rootCoord lam₀ + ((k : ℝ) + 1) * (S / (J : ℝ))) ^ 2 / 4
        have ha_k : 0 ≤ a_k := by dsimp [a_k]; positivity
        have hc_k : 0 < c_k := by
          dsimp [c_k]
          have h1 : 0 ≤ rootCoord lam₀ := by unfold rootCoord; positivity
          have h2 : 0 < ((k : ℝ) + 1) * (S / (J : ℝ)) := by positivity
          positivity
        have hac_k : a_k ≤ c_k := by
          dsimp [a_k, c_k]
          have h1 : 0 ≤ rootCoord lam₀ := by unfold rootCoord; positivity
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by nlinarith) 2) (by norm_num)
        have hgeom_k : (c_k - a_k) ^ 2 / c_k ≤ (S / (J : ℝ)) ^ 2 := by
          dsimp [a_k, c_k]
          set r₁ := rootCoord lam₀ + (k : ℝ) * (S / (J : ℝ))
          set r₂ := rootCoord lam₀ + ((k : ℝ) + 1) * (S / (J : ℝ))
          have hr1_nn : 0 ≤ r₁ := by dsimp [r₁]; unfold rootCoord; positivity
          have hr2_pos : 0 < r₂ := by
            dsimp [r₂]
            have h1 : 0 ≤ rootCoord lam₀ := by unfold rootCoord; positivity
            positivity
          have hdiff : r₂ - r₁ = S / (J : ℝ) := by dsimp [r₁, r₂]; ring
          have hsum_le : r₂ + r₁ ≤ 2 * r₂ := by linarith
          have hnum : (r₂ ^ 2 / 4 - r₁ ^ 2 / 4) ^ 2 = ((r₂ - r₁) ^ 2 * (r₂ + r₁) ^ 2) / 16 := by ring
          rw [hnum, div_le_iff₀ (by positivity)]
          have hsq_le : (r₂ + r₁) ^ 2 ≤ (2 * r₂) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hsum_le 2
          rw [hdiff]
          nlinarith [sq_nonneg (S / (J : ℝ))]
        obtain ⟨w_next, hnext_out, hnext_supp, hnext_card, hnext_mean, hnext_mi⟩ :=
          compress_one_cell hm hlam₀ ha_k hc_k hac_k hD_pos hgeom_k (by rw [hθ_eq]; exact hθ4)
            pts hpts0 w_k hpos_wk (cellSet k) (hcell_bounds k (by omega))
        refine ⟨w_next, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj1 hj2 i hi
          have hni : i ∉ cellSet k := by
            intro hk_mem
            have h1 : cellOf i = j := (Finset.mem_filter.mp hi).2
            have h2 : cellOf i = k := (Finset.mem_filter.mp hk_mem).2
            omega
          rw [hnext_out i hni, hwk_rest j (by omega) hj2 i hi]
        · intro i hi0
          exact hnext_supp i (hwk_supp i hi0)
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · have hcongr : (cellSet j).filter (fun i => w_next.pmf i ≠ 0) =
                (cellSet j).filter (fun i => w_k.pmf i ≠ 0) := by
              refine Finset.filter_congr fun i hi => ?_
              have hni : i ∉ cellSet k := by
                intro hk_mem
                have h1 : cellOf i = j := (Finset.mem_filter.mp hi).2
                have h2 : cellOf i = k := (Finset.mem_filter.mp hk_mem).2
                omega
              rw [hnext_out i hni]
            rw [hcongr]; exact hwk_card j hlt
          · exact hnext_card
        · exact hnext_mean.trans hwk_mean
        · rw [Finset.sum_range_succ, add_mul]
          have hwk_cell : ∑ i ∈ cellSet k, w_k.pmf i = ∑ i ∈ cellSet k, w.pmf i :=
            Finset.sum_congr rfl fun i hi => hwk_rest k le_rfl (by omega) i hi
          rw [hwk_cell, hθ_eq] at hnext_mi
          linarith
    obtain ⟨w', _, hw'_supp, hw'_card, hw'_mean, hw'_mi⟩ := hind J le_rfl
    -- Total support cardinality is `≤ ∑_{j < J} m = m * J`
    have htotal_card : (Finset.univ.filter (fun i => w'.pmf i ≠ 0)).card ≤ m * J := by
      have hsub : Finset.univ.filter (fun i => w'.pmf i ≠ 0) ⊆
          (Finset.range J).biUnion (fun j => (cellSet j).filter (fun i => w'.pmf i ≠ 0)) := by
        intro i hi
        refine Finset.mem_biUnion.mpr ⟨cellOf i, Finset.mem_range.mpr (hcellOf_lt i), ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩,
          (Finset.mem_filter.mp hi).2⟩
      calc (Finset.univ.filter (fun i => w'.pmf i ≠ 0)).card
          ≤ ((Finset.range J).biUnion (fun j => (cellSet j).filter (fun i => w'.pmf i ≠ 0))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.range J, ((cellSet j).filter (fun i => w'.pmf i ≠ 0)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range J, m := Finset.sum_le_sum fun j hj => hw'_card j (Finset.mem_range.mp hj)
        _ = m * J := by simp [mul_comm]
    -- Total cell weight sum equals `1`
    have htotal_W : ∑ j ∈ Finset.range J, ∑ i ∈ cellSet j, w.pmf i = 1 := by
      have hpart : ∑ j ∈ Finset.range J, ∑ i ∈ cellSet j, w.pmf i = ∑ i : Fin n, w.pmf i := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
          exact ⟨cellOf i, hcellOf_lt i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        · intro j₁ _ j₂ _ hne
          change Disjoint (cellSet j₁) (cellSet j₂)
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
      rw [hpart, w.sum_one]
    rw [htotal_W, one_mul] at hw'_mi
    exact ⟨w', hw'_supp, htotal_card, hw'_mean, hw'_mi⟩
  · -- Degenerate case: every positive-weight atom has `pts i + lam₀ = 0`, so pick one atom `i₀`!
    push_neg at hpos_atom
    have hex_i0 : ∃ i₀ : Fin n, 0 < w.pmf i₀ := by
      by_contra h0; push_neg at h0
      have : ∑ i : Fin n, w.pmf i ≤ 0 := Finset.sum_nonpos fun i _ => h0 i
      linarith [w.sum_one]
    obtain ⟨i₀, hi₀⟩ := hex_i0
    let w' : ProbDist (Fin n) :=
      { pmf := fun i => if i = i₀ then 1 else 0
        nonneg := fun i => by split_ifs <;> norm_num
        sum_one := by simp }
    have hall_zero : ∀ i : Fin n, w.pmf i > 0 → pts i = 0 ∧ lam₀ = 0 := fun i hi => by
      have hle := hpos_atom i hi
      exact ⟨by linarith [hpts0 i], by linarith [hpts0 i]⟩
    have hmi_eq : dtpcMINats lam₀ pts w = 0 := by
      rw [dtpcMINats_eq_countableMI hlam₀ pts hpts0 w]
      unfold countableMI
      -- All rows with positive weight are `poissonLaw 0`
      have hmix_eq : (mixLaw w (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀))).pmf =
          (poissonLaw 0 le_rfl).pmf := by
        ext y
        simp only [mixLaw, poissonRows, poissonLaw]
        have hcongr : ∑ i : Fin n, w.pmf i * poissonTrans 0 (pts i + lam₀) y =
            ∑ i : Fin n, w.pmf i * poissonTrans 0 0 y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases (w.nonneg i).eq_or_lt with h0 | hpos
          · simp [← h0]
          · obtain ⟨hp0, hl0⟩ := hall_zero i hpos
            rw [hp0, hl0, add_zero]
        rw [hcongr, ← Finset.sum_mul, w.sum_one, one_mul]
      have hH_mix : countableEntropy (mixLaw w (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀))) =
          countableEntropy (poissonLaw 0 le_rfl) := by
        unfold countableEntropy; rw [hmix_eq]
      have hH_avg : ∑ i : Fin n, w.pmf i * countableEntropy (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀) i) =
          countableEntropy (poissonLaw 0 le_rfl) := by
        have hcongr : ∑ i : Fin n, w.pmf i * countableEntropy (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀) i) =
            ∑ i : Fin n, w.pmf i * countableEntropy (poissonLaw 0 le_rfl) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases (w.nonneg i).eq_or_lt with h0 | hpos
          · simp [← h0]
          · obtain ⟨hp0, hl0⟩ := hall_zero i hpos
            simp [poissonRows, hp0, hl0]
        rw [hcongr, ← Finset.sum_mul, w.sum_one, one_mul]
      rw [hH_mix, hH_avg, sub_self]
    have hmi'_eq : dtpcMINats lam₀ pts w' = 0 := by
      rw [dtpcMINats_eq_countableMI hlam₀ pts hpts0 w']
      unfold countableMI
      have hmix_eq : (mixLaw w' (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀))).pmf =
          (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀) i₀).pmf := by
        ext y; simp [mixLaw, w']
      have hH1 : countableEntropy (mixLaw w' (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀))) =
          countableEntropy (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀) i₀) := by
        unfold countableEntropy; rw [hmix_eq]
      rw [hH1]; simp [w']
    refine ⟨w', ?_, ?_, ?_, ?_⟩
    · intro i hi0
      have hne : i ≠ i₀ := fun heq => by subst heq; linarith
      simp [w', hne]
    · have hfilt : Finset.univ.filter (fun i => w'.pmf i ≠ 0) = {i₀} := by
        ext i; simp [w']
      rw [hfilt, Finset.card_singleton]
      nlinarith
    · have h1 : ∑ i : Fin n, w'.pmf i * pts i = 0 := by
        simp [w', (hall_zero i₀ hi₀).1]
      have h2 : ∑ i : Fin n, w.pmf i * pts i = 0 := Finset.sum_eq_zero fun i _ => by
        rcases (w.nonneg i).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [(hall_zero i hpos).1, mul_zero]
      rw [h1, h2]
    · rw [hmi_eq, hmi'_eq, sub_zero]; exact hloss_nn

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

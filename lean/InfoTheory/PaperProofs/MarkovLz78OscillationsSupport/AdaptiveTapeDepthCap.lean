import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeStackLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTLogCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackObservations

/-! The observed finite stack prefixes agree with the true tape and
satisfy the simultaneous logarithmic depth cutoff. -/

noncomputable section

open Finset MeasureTheory Filter
open scoped BigOperators Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstStackObservations_getElem_depth {s : ℕ} (D : Finset (List (Fin s)))
    (xs : List (ℕ → Fin s)) (k : ℕ) (hk : k < xs.length) :
    ((dstStackObservations D xs)[k]'(by simpa only [dstStackObservations_length] using hk)).1 =
      dstInsertDepth (dstStackFold D (xs.take k)) xs[k] := by
  induction xs generalizing D k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < xs.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk
      simpa only [dstStackObservations, List.getElem_cons_succ, List.take_succ_cons, dstStackFold,
        List.foldl_cons] using ih (dstInsert D x) k hk'

private theorem stackObservation_depth_long_match {s m : ℕ} (w : Fin m → ℕ → Fin s)
    (R : ℕ) (hR : 1 ≤ R) (obs : ℕ × Fin s)
    (hObs : obs ∈ dstStackObservations ∅ (List.ofFn w)) (hLong : R < obs.1) :
    ∃ a b : Fin m, a < b ∧
      (fun l : Fin (R - 1) => w a (l.val + 1)) = (fun l => w b (l.val + 1)) := by
  let xs := List.ofFn w
  obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hObs
  have hk' : k < xs.length := by simpa only [dstStackObservations_length] using hk
  have hDepth := dstStackObservations_getElem_depth (∅ : Finset (List (Fin s))) xs k hk'
  have hInsert : R < dstInsertDepth (dstStackFold ∅ (xs.take k)) xs[k] := by
    rw [← hDepth, hAt]
    exact hLong
  obtain ⟨y, hy, hPref⟩ := dstInsertion_long_matches_earlier (xs.take k) xs[k] hR hInsert
  obtain ⟨l, hl, hY⟩ := List.mem_iff_getElem.mp hy
  have hlk : l < k := by
    have hLt : l < min k xs.length := by simpa only [List.length_take] using hl
    exact hLt.trans_le (min_le_left _ _)
  have hl' : l < xs.length := hlk.trans hk'
  have hTake : (xs.take k)[l]'hl = xs[l]'hl' := List.getElem_take
  have hY' : xs[l] = y := hTake.symm.trans hY
  let a : Fin m := ⟨l, by simpa only [xs, List.length_ofFn] using hl'⟩
  let b : Fin m := ⟨k, by simpa only [xs, List.length_ofFn] using hk'⟩
  refine ⟨a, b, hlk, ?_⟩
  funext j
  have hj : j.val + 1 < R := by have := j.isLt; omega
  have hEq := congrFun (List.ofFn_injective hPref).symm (⟨j.val + 1, hj⟩ : Fin R)
  rw [← hY'] at hEq
  simpa only [xs, a, b, List.getElem_ofFn] using hEq

/-- A depth above the cutoff anywhere in the first `m` words of any
state stack requires a pairwise suffix match among those words. -/
theorem independentMarkovTape_long_depth_le {s : ℕ} (M : PosMarkov s) (m R : ℕ) (hR : 1 ≤ R) :
    (independentMarkovTapeLaw M).real {v : MarkovTape s |
        ∃ i : Fin s, ∃ p ∈ dstStackObservations ∅
          (List.ofFn (fun k : Fin m => markovTapeFeed v i k.val)), R < p.1} ≤
      (s : ℝ) * (m : ℝ) ^ 2 * M.pMax ^ (R - 1) := by
  classical
  let μ := independentMarkovTapeLaw M
  let E (u : Fin s × Fin m × Fin m) : Set (MarkovTape s) :=
    if u.2.1 < u.2.2 then {v | observedSuffix (R - 1) (v (u.1, u.2.1.val)) =
      observedSuffix (R - 1) (v (u.1, u.2.2.val))} else ∅
  have hCover : {v : MarkovTape s | ∃ i : Fin s, ∃ p ∈ dstStackObservations ∅
      (List.ofFn (fun k : Fin m => markovTapeFeed v i k.val)), R < p.1} ⊆ ⋃ u, E u := by
    rintro v ⟨i, p, hp, hDepth⟩
    obtain ⟨a, b, hLt, hEq⟩ := stackObservation_depth_long_match _ R hR p hp hDepth
    exact Set.mem_iUnion.mpr ⟨(i, a, b), by
      rw [show E (i, a, b) = _ from if_pos hLt]
      exact hEq⟩
  have hEach (u : Fin s × Fin m × Fin m) : μ.real (E u) ≤ M.pMax ^ (R - 1) := by
    by_cases hu : u.2.1 < u.2.2
    · have hAddr : (u.1, u.2.1.val) ≠ (u.1, u.2.2.val) :=
        fun h => hu.ne (Fin.ext (congrArg Prod.snd h))
      simp only [E, if_pos hu]
      exact independentMarkovTape_suffix_match_le M hAddr (R - 1)
    · simp only [E, if_neg hu, measureReal_empty]
      exact pow_nonneg M.pMax_pos.le _
  calc
    _ ≤ μ.real (⋃ u, E u) := measureReal_mono hCover
    _ ≤ ∑ u, μ.real (E u) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Fin s × Fin m × Fin m, M.pMax ^ (R - 1) := Finset.sum_le_sum fun u _ => hEach u
    _ = _ := by simp [pow_two, mul_assoc]

/-- The logarithmic cutoff in the paper bounds the simultaneous
exception probability by the required polynomial margin. -/
theorem independentMarkovTape_log_cutoff_tail {s : ℕ} (M : PosMarkov s) (m : ℕ) (hs : s ≤ m + 2) :
    (independentMarkovTapeLaw M).real {v : MarkovTape s |
        ∃ i : Fin s, ∃ p ∈ dstStackObservations ∅
          (List.ofFn (fun k : Fin m => markovTapeFeed v i k.val)),
            dstLogCutoff M.pMax 11 m < p.1} ≤ ((m : ℝ) + 2) ^ (-8 : ℝ) :=
  (independentMarkovTape_long_depth_le M m _ (dstLogCutoff_pos _ _ _)).trans
    (dstLogCutoff_all_pairs M.pMax_pos M.pMax_lt_one s m hs)

/-- A positive fractional power dominates the logarithmic loss in the
depth-tail exponent by arbitrarily many powers of the sample size. -/
theorem dstLogCutoff_exp_tail_eventually {c : ℝ} (hc : 0 < c) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-(c * x ^ (1 / 3 : ℝ) / (Real.log x) ^ 2)) ≤ x ^ (-A) := by
  have hSmall := (isLittleO_log_rpow_rpow_atTop 3
    (by norm_num : (0 : ℝ) < 1 / 3)).bound (div_pos hc hA)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hSmall] with x hx h
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hPow : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have hCube := h
  have hLogPower : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
    simpa using Real.rpow_natCast (Real.log x) 3
  rw [hLogPower, Real.norm_of_nonneg (pow_nonneg hlog.le _), Real.norm_of_nonneg hPow] at hCube
  have hCube' : A * (Real.log x) ^ 3 ≤ c * x ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ A * (c / A * x ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hCube hA.le
      _ = _ := by field_simp
  have hDiv : A * Real.log x ≤ c * x ^ (1 / 3 : ℝ) / (Real.log x) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
    calc
      _ = A * (Real.log x) ^ 3 := by ring
      _ ≤ _ := hCube'
  rw [Real.rpow_def_of_pos hx0 (-A)]
  apply Real.exp_le_exp.mpr
  linarith

/-- The logarithmically capped depth tails are eventually bounded by a
fixed inverse power, uniformly over all nonempty stack prefixes. -/
theorem dstLogCutoff_boundedDiff_tail_eventually {s : ℕ} (M : PosMarkov s) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ m →
      Real.exp (-2 * (((m : ℝ) + 2) ^ (2 / 3 : ℝ)) ^ 2 /
        ((k : ℝ) * (2 * (dstLogCutoff M.pMax 11 m : ℝ)) ^ 2)) ≤ ((m : ℝ) + 2) ^ (-9 : ℝ) := by
  have hLp : Real.log M.pMax < 0 := Real.log_neg M.pMax_pos M.pMax_lt_one
  let a : ℝ := 11 / (-Real.log M.pMax)
  let K : ℝ := a + 2 / Real.log 2
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ a := div_nonneg (by norm_num) (neg_nonneg.mpr hLp.le)
  have hK : 0 < K := add_pos_of_nonneg_of_pos ha (div_pos (by norm_num) hLogTwo)
  let c := 1 / (2 * K ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hB : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hB.eventually (dstLogCutoff_exp_tail_eventually hc 9 (by norm_num))]
    with m hm
  intro k hk hkm
  let b : ℝ := (m : ℝ) + 2
  let R : ℝ := (dstLogCutoff M.pMax 11 m : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hlogB : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) (by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hlog := hLogTwo.trans_le hlogB
  have hR : R ≤ K * Real.log b := by
    have hCeil : (⌈a * Real.log b⌉₊ : ℝ) < a * Real.log b + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg ha hlog.le)
    have hConst : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log b := by
      calc
        _ = (2 / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogB (by positivity)
    simp only [R, dstLogCutoff, Nat.cast_add, Nat.cast_one]
    change 1 + (⌈a * Real.log b⌉₊ : ℝ) ≤ K * Real.log b
    dsimp only [K]
    linarith
  have hRpos : 0 < R := by
    have hNat : 0 < dstLogCutoff M.pMax 11 m := dstLogCutoff_pos M.pMax 11 m
    change 0 < (dstLogCutoff M.pMax 11 m : ℝ)
    exact_mod_cast hNat
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkB : (k : ℝ) ≤ b := (by exact_mod_cast hkm : (k : ℝ) ≤ (m : ℝ)).trans (by dsimp [b]; linarith)
  have hDen : (k : ℝ) * (2 * R) ^ 2 ≤ b * (2 * K * Real.log b) ^ 2 := by
    apply mul_le_mul hkB (pow_le_pow_left₀ (by positivity) _ _) (by positivity) hb.le
    linarith
  have hExp : c * b ^ (1 / 3 : ℝ) / (Real.log b) ^ 2 =
      2 * (b ^ (2 / 3 : ℝ)) ^ 2 / (b * (2 * K * Real.log b) ^ 2) := by
    have hPow : (b ^ (2 / 3 : ℝ)) ^ 2 = b * b ^ (1 / 3 : ℝ) := by
      calc
        _ = b ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
          norm_num
        _ = b ^ (1 : ℝ) * b ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hb]; norm_num
        _ = _ := by rw [Real.rpow_one]
    rw [hPow]
    dsimp only [c]
    field_simp [hb.ne', hK.ne', hlog.ne'] <;> ring
  change _ ≤ b ^ (-9 : ℝ)
  refine le_trans (Real.exp_le_exp.mpr ?_) hm
  change -2 * (b ^ (2 / 3 : ℝ)) ^ 2 / ((k : ℝ) * (2 * R) ^ 2) ≤
      -(c * b ^ (1 / 3 : ℝ) / (Real.log b) ^ 2)
  rw [hExp, show -2 * (b ^ (2 / 3 : ℝ)) ^ 2 / ((k : ℝ) * (2 * R) ^ 2) =
    -(2 * (b ^ (2 / 3 : ℝ)) ^ 2 / ((k : ℝ) * (2 * R) ^ 2)) by ring]
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen)

private theorem listForall₂_ofFn {α β : Type*} (R : α → β → Prop) {n : ℕ}
    (a : Fin n → α) (b : Fin n → β) (h : ∀ i, R (a i) (b i)) :
    List.Forall₂ R (List.ofFn a) (List.ofFn b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih (Fin.tail a) (Fin.tail b) (fun i => h i.succ))

/-- The first `k` tape words determine the actual independent stack
observations through their first `k+1` letters alone. -/
theorem markovTapeStack_observe_eq_raw {s : ℕ} (v : MarkovTape s) (i : Fin s) (k : ℕ) :
    observeMarkovTape i (markovTapeStackWindow i k k v) =
      dstStackObservations ∅ (List.ofFn (fun l : Fin k => v (i, l.val))) := by
  let a (l : Fin k) := padStackWord i (markovTapeStackWindow i k k v l)
  let b (l : Fin k) := v (i, l.val)
  change dstStackObservations ∅ (List.ofFn a) = dstStackObservations ∅ (List.ofFn b)
  apply dstStackObservations_eq_of_window _ _ _ (N := k + 1)
  · simp
  · refine listForall₂_ofFn _ _ _ fun l r hr => ?_
    simp [a, b, padStackWord, hr, markovTapeStackWindow]

/-- On tapes with the prescribed heads, the observation window is
exactly the actual adaptive stack's fixed-size prefix. -/
theorem markovTapeStack_observe_eq_feed {s : ℕ} (v : MarkovTape s)
    (hHead : ∀ a, v a 0 = a.1) (i : Fin s) (k : ℕ) :
    observeMarkovTape i (markovTapeStackWindow i k k v) =
      dstStackObservations ∅ (adaptiveStackWords (markovTapeFeed v) i k) := by
  rw [markovTapeStack_observe_eq_raw]
  unfold adaptiveStackWords
  congr 1
  apply congrArg List.ofFn
  funext l r
  cases r with
  | zero => exact hHead (i, l.val)
  | succ r => rfl

private theorem dstStackObservations_take {s : ℕ} (D : Finset (List (Fin s))) (xs : List (ℕ → Fin s))
    (k : ℕ) : dstStackObservations D (xs.take k) = (dstStackObservations D xs).take k := by
  induction xs generalizing D k with
  | nil => simp [dstStackObservations]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [dstStackObservations, List.take_succ_cons, ih]

/-- Increasing the sampled stack size preserves every observation in
the original fixed-size prefix, including its mark and its depth. -/
theorem markovTapeStack_observe_take {s : ℕ} (v : MarkovTape s) (i : Fin s) {k m : ℕ} (hkm : k ≤ m) :
    observeMarkovTape i (markovTapeStackWindow i k k v) =
      (observeMarkovTape i (markovTapeStackWindow i m m v)).take k := by
  rw [markovTapeStack_observe_eq_raw, markovTapeStack_observe_eq_raw, ← dstStackObservations_take]
  congr 1
  apply List.ext_getElem
  · simp [List.length_take, min_eq_left hkm]
  · intro n hn hn'
    simp only [List.getElem_take, List.getElem_ofFn]

/-- The finite event that at least one depth in a state stack exceeds
the cutoff, at the maximum sampled stack size. -/
def markovTapeBadDepth {s : ℕ} (m R : ℕ) : Set (MarkovTape s) :=
  {v | ∃ i : Fin s, ∃ p ∈ observeMarkovTape i (markovTapeStackWindow i m m v), R < p.1}

theorem measurableSet_markovTapeBadDepth {s : ℕ} (m R : ℕ) : MeasurableSet (markovTapeBadDepth (s := s) m R) := by
  rw [show markovTapeBadDepth (s := s) m R = ⋃ i : Fin s,
    (markovTapeStackWindow i m m) ⁻¹' {w | ∃ p ∈ observeMarkovTape i w, R < p.1} by
      ext v; simp [markovTapeBadDepth]]
  exact MeasurableSet.iUnion fun i =>
    (measurable_markovTapeStackWindow i m m) MeasurableSet.of_discrete

/-- The finite high-depth event has the geometric pair bound. -/
theorem markovTapeBadDepth_prob_le {s : ℕ} (M : PosMarkov s) (m R : ℕ) (hR : 1 ≤ R) :
    (independentMarkovTapeLaw M).real (markovTapeBadDepth m R) ≤
      (s : ℝ) * (m : ℝ) ^ 2 * M.pMax ^ (R - 1) := by
  let G : Set (MarkovTape s) := {v | ∃ i : Fin s, ∃ p ∈ dstStackObservations ∅
    (List.ofFn (fun k : Fin m => markovTapeFeed v i k.val)), R < p.1}
  have hEq : markovTapeBadDepth m R =ᵐ[independentMarkovTapeLaw M] G := by
    filter_upwards [independentMarkovTape_head_ae M] with v hv
    simp only [markovTapeBadDepth, G, Set.mem_ofPred_eq, markovTapeStack_observe_eq_feed v hv, adaptiveStackWords]
  rw [measureReal_congr hEq]
  exact independentMarkovTape_long_depth_le M m R hR

/-- Outside the maximum-stack high-depth event, the depth cutoff is
inactive for every stack prefix up to that size. -/
theorem markovTapeStack_observe_capped_eq {s : ℕ} (v : MarkovTape s) (i : Fin s)
    {k m R : ℕ} (hkm : k ≤ m) (hv : v ∉ markovTapeBadDepth m R) :
    ((observeMarkovTape i (markovTapeStackWindow i k k v)).map (fun p => min R p.1)).sum =
      ((observeMarkovTape i (markovTapeStackWindow i k k v)).map Prod.fst).sum := by
  congr 1
  apply List.map_congr_left
  intro p hp
  apply min_eq_right
  by_contra h
  apply hv
  rw [markovTapeStack_observe_take v i hkm] at hp
  exact ⟨i, p, List.mem_of_mem_take hp, lt_of_not_ge h⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations

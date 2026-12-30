import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveWeightContinuity

/-! Profile stability converts simultaneous stack approximations to the
elapsed-length expansion, uniformly on the good events. -/

noncomputable section

open Finset Set Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The entropy and depth weights vary uniformly near the balance row. -/
theorem adaptive_weights_near_balance {s : ℕ} (M : PosMarkov s)
    {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (A : Fin s → ℝ → ℝ) (hA : ∀ i, Continuous (A i))
    {d : ℝ} (hd : 0 < d) (hPer : ∀ i, Function.Periodic (A i) d)
    {E : ℝ} (hE : 0 < E) :
    ∃ δ > 0, ∀ x (q : Fin s → ℝ), PosMarkov.IsProbVec q →
      PosMarkov.l1Dist q (M.balanceFixedPoint hT x) < δ →
      ∀ i, |q i * (Real.log (q i) + M.entropyRate * A i (x + Real.log (q i))) -
        M.balanceFixedPoint hT x i * (Real.log (M.balanceFixedPoint hT x i) +
          M.entropyRate * A i (x + Real.log (M.balanceFixedPoint hT x i)))| < E := by
  let r := M.eps / 2
  have hr : 0 < r := div_pos M.eps_pos (by norm_num)
  choose δ hδ hMod using fun i => adaptive_depth_weight_uniform (hA i) hd hr (hPer i)
    M.entropyRate E hE
  let D := (Finset.univ : Finset (Fin s)).inf' M.univ_nonempty δ
  have hD : 0 < D := by
    unfold D
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hδ i
  refine ⟨min r D, lt_min hr hD, fun x q hq hNear i => ?_⟩
  let p := M.balanceFixedPoint hT x
  have hp := M.balanceFixedPoint_isProbVec hT x
  have hCoord : |q i - p i| < min r D :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (q j - p j))
      (Finset.mem_univ i)) hNear
  have hPlo := M.eps_le_balanceFixedPoint hT x i
  have hP : p i ∈ Icc r 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [p, r] at *
      linarith only [hPlo, M.eps_pos]
    · rw [← hp.2]
      exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  have hQ : q i ∈ Icc r 1 := by
    refine ⟨?_, ?_⟩
    · have h := neg_lt_of_abs_lt (hCoord.trans_le (min_le_left _ _))
      dsimp [p, r] at *
      linarith only [h, hPlo]
    · rw [← hq.2]
      exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
  have hDle : D ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
  exact hMod i x (q i) (p i) hQ hP
    (hCoord.trans_le ((min_le_right _ _).trans hDle))

/-- Simultaneous stack approximations supply the asymptotic part of the
adaptive elapsed-length hypothesis. The stack counts and observations
can depend arbitrarily on the same input, provided their conservation
and total-error bounds hold on the good events. -/
theorem adaptive_elapsed_uniform_on_good_events {Ω : Type*} {s : ℕ} (M : PosMarkov s)
    {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T)
    (A : Fin s → ℝ → ℝ) (hA : ∀ i, Continuous (A i))
    {d : ℝ} (hd : 0 < d) (hPer : ∀ i, Function.Periodic (A i) d)
    (G : ℕ → Set Ω) (count : ℕ → Ω → Fin s → ℕ)
    (marks : ℕ → Ω → Fin s → Fin s → ℝ) (depth : ℕ → Ω → Fin s → ℝ)
    (hCount : ∀ m ω, ∑ i, count m ω i = m)
    (hBoundary : ∀ m ω, ω ∈ G m → ∑ j, |(count m ω j : ℝ) - ∑ i, marks m ω i j| ≤ 2)
    (hMark : ∀ E > 0, ∀ᶠ m in atTop, ∀ ω ∈ G m, ∀ i j,
      |marks m ω i j / (m : ℝ) - PosMarkov.scaledMark T i (Real.log (m : ℝ))
        ((count m ω i : ℝ) / m) j| ≤ E)
    (hDepth : ∀ E > 0, ∀ᶠ m in atTop, ∀ ω ∈ G m, ∀ i,
      |M.entropyRate * depth m ω i / (m : ℝ) -
        (count m ω i : ℝ) / m * (Real.log (count m ω i : ℝ) +
          M.entropyRate * A i (Real.log (count m ω i : ℝ)))| ≤ E) :
    ∀ E > 0, ∀ᶠ m in atTop, ∀ ω ∈ G m,
      |M.entropyRate * (∑ i, depth m ω i) / (m : ℝ) -
        (Real.log (m : ℝ) + M.profileB hT A (Real.log (m : ℝ)))| ≤ E := by
  intro E hE
  have hs : 0 < (s : ℝ) := by exact_mod_cast M.s_pos
  let e := E / (2 * (s : ℝ))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hWeight⟩ := adaptive_weights_near_balance M hT A hA hd hPer he
  let c := (s : ℝ) * M.eps
  have hc : 0 < c := mul_pos hs M.eps_pos
  let b := δ * c / (2 * (s : ℝ) ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hTarget : ∀ᶠ m : ℕ in atTop, 2 / (m : ℝ) < δ * c / 2 := by
    have hLim : Tendsto (fun m : ℕ => 2 / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hLim.eventually_lt_const (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hTarget, hMark b hb, hDepth e he]
    with m hm hmLim hmMark hmDepth
  intro ω hω
  let q : Fin s → ℝ := fun i => (count m ω i : ℝ) / m
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hQ : PosMarkov.IsProbVec q := by
    refine ⟨fun _ => by unfold q; positivity, ?_⟩
    simp only [q, ← Finset.sum_div, ← Nat.cast_sum, hCount, div_self hmR.ne']
  have hBal := adaptive_balance_of_stack_mark_errors M hT hm (count m ω) (hCount m ω)
    (marks m ω) (Real.log (m : ℝ)) b (hBoundary m ω hω) (hmMark ω hω)
  have hFact : (s : ℝ) ^ 2 * b = δ * c / 2 := by
    unfold b
    field_simp
  have hNear : PosMarkov.l1Dist q (M.balanceFixedPoint hT (Real.log (m : ℝ))) < δ := by
    refine hBal.trans_lt ((div_lt_iff₀ hc).mpr ?_)
    rw [hFact]
    linarith only [hmLim]
  have hApprox i := (hWeight (Real.log (m : ℝ)) q hQ hNear i).le
  have hElapsed := adaptive_elapsed_error_of_stack_depth_errors M hT A hm
    (count m ω) (hCount m ω) (depth m ω) e e (hmDepth ω hω) hApprox
  have hEq : (s : ℝ) * (e + e) = E := by
    unfold e
    field_simp
    ring
  exact hEq ▸ hElapsed

end InfoTheory.PaperProofs.MarkovLz78Oscillations

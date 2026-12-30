import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin

/-! The convex piecewise-linear function in Lemma 1(2) is the upper envelope
of the lines through consecutive geometric grid points. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The line through the two consecutive values of the shifted Bellman potential. -/
def phiLine (q : ℝ) (V : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  phiSeq q V (i + 1) +
    ((phiSeq q V i - phiSeq q V (i + 1)) / (xGrid q i - xGrid q (i + 1))) *
      (x - xGrid q (i + 1))

/-- The piecewise-linear interpolation on the positive geometric grid. -/
def phiInterpolation (q : ℝ) (V : ℕ → ℝ) (x : ℝ) : ℝ :=
  sSup (Set.range (fun i => phiLine q V i x))

theorem phiInterpolation_convex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    (hslack : ∀ i j, i < j → 0 ≤ edgeSlack q V z i j)
    (htight : ∀ i, 1 ≤ i → ∃ j, i < j ∧ edgeSlack q V z i j = 0) :
    ConvexOn ℝ (Set.Ioc 0 1) (phiInterpolation q V) ∧
      ∀ i : ℕ, Set.EqOn (phiInterpolation q V) (phiLine q V i)
        (Set.Icc (xGrid q (i + 1)) (xGrid q i)) := by
  have hstep (i : ℕ) : 0 < xGrid q i - xGrid q (i + 1) :=
    edgeWeight_pos hq0 hq1 (Nat.lt_succ_self i)
  have hright (i : ℕ) : phiLine q V i (xGrid q i) = phiSeq q V i := by
    unfold phiLine
    rw [div_mul_cancel₀ _ (hstep i).ne']
    ring
  have hleft (i : ℕ) : phiLine q V i (xGrid q (i + 1)) = phiSeq q V (i + 1) := by
    simp [phiLine]
  have hcenter (i : ℕ) (x : ℝ) :
      phiLine q V i x = phiSeq q V i +
        ((phiSeq q V i - phiSeq q V (i + 1)) / (xGrid q i - xGrid q (i + 1))) *
          (x - xGrid q i) := by
    unfold phiLine
    field_simp [(hstep i).ne']
    ring
  have hline_node (i k : ℕ) : phiLine q V i (xGrid q k) ≤ phiSeq q V k := by
    rcases lt_trichotomy k i with h | rfl | h
    · rw [hcenter]
      have hm := phi_secant_mono hq0 hq1 V z hslack htight h (Nat.lt_succ_self i)
      have hdx : 0 < xGrid q k - xGrid q i := edgeWeight_pos hq0 hq1 h
      have hmul := (le_div_iff₀ hdx).mp hm
      linarith
    · exact (hright _).le
    · rcases (show i + 1 ≤ k by omega).eq_or_lt with rfl | hk
      · exact (hleft _).le
      · have hm := phi_secant_mono hq0 hq1 V z hslack htight (Nat.lt_succ_self i) hk
        have hdx : 0 < xGrid q (i + 1) - xGrid q k := edgeWeight_pos hq0 hq1 hk
        have hmul := (div_le_iff₀ hdx).mp hm
        unfold phiLine
        linarith
  have hline_dom (i k : ℕ) (x : ℝ)
      (hx : x ∈ Set.Icc (xGrid q (i + 1)) (xGrid q i)) :
      phiLine q V k x ≤ phiLine q V i x := by
    let θ := (x - xGrid q (i + 1)) / (xGrid q i - xGrid q (i + 1))
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) (hstep i).le
    have hθ1 : θ ≤ 1 := (div_le_iff₀ (hstep i)).mpr (by linarith [hx.2])
    have hxsum : θ * xGrid q i + (1 - θ) * xGrid q (i + 1) = x := by
      dsimp [θ]
      field_simp [(hstep i).ne']
      ring
    have hl (j : ℕ) :
        θ * phiLine q V j (xGrid q i) + (1 - θ) * phiLine q V j (xGrid q (i + 1)) =
          phiLine q V j x := by
      conv_rhs => rw [← hxsum]
      unfold phiLine
      ring
    rw [← hl k, ← hl i, hright, hleft]
    exact add_le_add (mul_le_mul_of_nonneg_left (hline_node k i) hθ0)
      (mul_le_mul_of_nonneg_left (hline_node k (i + 1)) (sub_nonneg.mpr hθ1))
  have hrange (i : ℕ) (x : ℝ)
      (hx : x ∈ Set.Icc (xGrid q (i + 1)) (xGrid q i)) :
      BddAbove (Set.range (fun k => phiLine q V k x)) :=
    ⟨phiLine q V i x, by rintro _ ⟨k, rfl⟩; exact hline_dom i k x hx⟩
  have hpiece (i : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (xGrid q (i + 1)) (xGrid q i)) :
      phiInterpolation q V x = phiLine q V i x := by
    exact le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hline_dom i k x hx))
      (le_csSup (hrange i x hx) ⟨i, rfl⟩)
  have hcover (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
      ∃ i, x ∈ Set.Icc (xGrid q (i + 1)) (xGrid q i) := by
    have hlim : Tendsto (fun i => xGrid q (i + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - q)
        (by linarith : 1 - q < 1)).comp (tendsto_add_atTop_nat 1)
    have hbelow : ∃ i, xGrid q (i + 1) ≤ x :=
      (hlim.eventually (gt_mem_nhds hx.1)).exists.imp (fun _ h => h.le)
    refine ⟨Nat.find hbelow, Nat.find_spec hbelow, ?_⟩
    cases hi : Nat.find hbelow with
    | zero => simpa [xGrid] using hx.2
    | succ i => exact (lt_of_not_ge (Nat.find_min hbelow (by omega : i < Nat.find hbelow))).le
  refine ⟨⟨convex_Ioc _ _, ?_⟩, hpiece⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨i, hxi⟩ := hcover x hx
  obtain ⟨j, hyj⟩ := hcover y hy
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k, rfl⟩
  have hxl := le_csSup (hrange i x hxi) (Set.mem_range_self k)
  have hyl := le_csSup (hrange j y hyj) (Set.mem_range_self k)
  change phiLine q V k (a * x + b * y) ≤ a * phiInterpolation q V x + b * phiInterpolation q V y
  have hl : phiLine q V k (a * x + b * y) = a * phiLine q V k x + b * phiLine q V k y := by
    rw [show b = 1 - a by linarith]
    unfold phiLine
    ring
  rw [hl]
  exact add_le_add (mul_le_mul_of_nonneg_left hxl ha) (mul_le_mul_of_nonneg_left hyl hb)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

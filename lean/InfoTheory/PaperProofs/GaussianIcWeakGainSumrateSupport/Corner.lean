import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Limits

/-!
# Two-phase schedules with private power on one side at a time

Achievability with an `O(1/P)` deficit for Theorem 5(c) and Theorem 6.
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open Real Set Filter Topology
open InfoTheory.Problems.GaussianInterferenceChannel
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero)

/-- Two-phase membership, spelled out. -/
lemma two_phase_mem {a b P₁ P₂ R₁ R₂ q c₁ u₁ d₁ v₁ c₂ u₂ d₂ v₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (n1 : 0 ≤ c₁ ∧ 0 ≤ u₁ ∧ 0 ≤ d₁ ∧ 0 ≤ v₁)
    (n2 : 0 ≤ c₂ ∧ 0 ≤ u₂ ∧ 0 ≤ d₂ ∧ 0 ≤ v₂)
    (hP₁ : q * (c₁ + u₁) + (1 - q) * (c₂ + u₂) ≤ P₁)
    (hP₂ : q * (d₁ + v₁) + (1 - q) * (d₂ + v₂) ≤ P₂)
    (k1 : R₁ ≤ q * cap ((c₁ + u₁) / (1 + a ^ 2 * v₁)) + (1 - q) * cap ((c₂ + u₂) / (1 + a ^ 2 * v₂)))
    (k2 : R₂ ≤ q * cap ((d₁ + v₁) / (1 + b ^ 2 * u₁)) + (1 - q) * cap ((d₂ + v₂) / (1 + b ^ 2 * u₂)))
    (k3 : R₁ + R₂ ≤ q * (cap ((c₁ + u₁ + a ^ 2 * d₁) / (1 + a ^ 2 * v₁)) +
        cap (v₁ / (1 + b ^ 2 * u₁))) +
      (1 - q) * (cap ((c₂ + u₂ + a ^ 2 * d₂) / (1 + a ^ 2 * v₂)) + cap (v₂ / (1 + b ^ 2 * u₂))))
    (k4 : R₁ + R₂ ≤ q * (cap (u₁ / (1 + a ^ 2 * v₁)) +
        cap ((d₁ + v₁ + b ^ 2 * c₁) / (1 + b ^ 2 * u₁))) +
      (1 - q) * (cap (u₂ / (1 + a ^ 2 * v₂)) + cap ((d₂ + v₂ + b ^ 2 * c₂) / (1 + b ^ 2 * u₂))))
    (k5 : R₁ + R₂ ≤ q * (cap ((u₁ + a ^ 2 * d₁) / (1 + a ^ 2 * v₁)) +
        cap ((v₁ + b ^ 2 * c₁) / (1 + b ^ 2 * u₁))) +
      (1 - q) * (cap ((u₂ + a ^ 2 * d₂) / (1 + a ^ 2 * v₂)) +
        cap ((v₂ + b ^ 2 * c₂) / (1 + b ^ 2 * u₂))))
    (k6 : 2 * R₁ + R₂ ≤ q * (cap ((c₁ + u₁ + a ^ 2 * d₁) / (1 + a ^ 2 * v₁)) +
        cap (u₁ / (1 + a ^ 2 * v₁)) + cap ((v₁ + b ^ 2 * c₁) / (1 + b ^ 2 * u₁))) +
      (1 - q) * (cap ((c₂ + u₂ + a ^ 2 * d₂) / (1 + a ^ 2 * v₂)) +
        cap (u₂ / (1 + a ^ 2 * v₂)) + cap ((v₂ + b ^ 2 * c₂) / (1 + b ^ 2 * u₂))))
    (k7 : R₁ + 2 * R₂ ≤ q * (cap ((d₁ + v₁ + b ^ 2 * c₁) / (1 + b ^ 2 * u₁)) +
        cap (v₁ / (1 + b ^ 2 * u₁)) + cap ((u₁ + a ^ 2 * d₁) / (1 + a ^ 2 * v₁))) +
      (1 - q) * (cap ((d₂ + v₂ + b ^ 2 * c₂) / (1 + b ^ 2 * u₂)) +
        cap (v₂ / (1 + b ^ 2 * u₂)) + cap ((u₂ + a ^ 2 * d₂) / (1 + a ^ 2 * v₂)))) :
    InGaussianHKRegion a b P₁ P₂ R₁ R₂ := by
  refine ⟨hR₁, hR₂, 2, ![q, 1 - q], ![c₁, c₂], ![u₁, u₂], ![d₁, d₂], ![v₁, v₂], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact q0
    · exact sub_nonneg.2 q1
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i
    · exact n1
    · exact n2
  · rw [Fin.sum_univ_two]; exact hP₁
  · rw [Fin.sum_univ_two]; exact hP₂
  all_goals simp only [Fin.sum_univ_two]
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7

/-- The private gain of the active phase, with an explicit `1/P` deficit. -/
lemma B0_corner {g c P : ℝ} (g0 : 0 < g) (g1 : g < 1) (hc : 0 < c) (hP : 0 < P) :
    log2 (1 / g) - 1 / (g ^ 2 * c * log 2) / P ≤ log2 (B0 g 1 (1 / (1 + g * (c * P)))) := by
  have l := l2
  set y := 1 / (1 + g * (c * P)) with hy
  have N : 0 < 1 + g * (c * P) := by positivity
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 := by rw [hy, div_le_one N]; have : 0 < g * (c * P) := by positivity
                        linarith
  have yb : y ≤ 1 / (g * c * P) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have x0 : g ≤ 1 - y * (1 - g) := by nlinarith
  have xp : 0 < 1 - y * (1 - g) := g0.trans_le x0
  have e : B0 g 1 y = 1 / g * (1 - y * (1 - g)) := by unfold B0; field_simp; ring
  rw [e, log2_mul' (by positivity) xp]
  have k := one_sub_inv_le_log_of_pos xp
  have k2 : -(1 / (g ^ 2 * c) / P) ≤ 1 - (1 - y * (1 - g))⁻¹ := by
    have : 1 - (1 - y * (1 - g))⁻¹ = -(y * (1 - g) / (1 - y * (1 - g))) := by field_simp; ring
    rw [this, neg_le_neg_iff, div_le_iff₀ xp]
    have h1 : y * (1 - g) ≤ 1 / (g * c * P) := by nlinarith
    have h2 : 1 / (g ^ 2 * c) / P * g ≤ 1 / (g ^ 2 * c) / P * (1 - y * (1 - g)) :=
      mul_le_mul_of_nonneg_left x0 (by positivity)
    have h3 : 1 / (g ^ 2 * c) / P * g = 1 / (g * c * P) := by field_simp
    linarith
  have : -(1 / (g ^ 2 * c * log 2) / P) ≤ log2 (1 - y * (1 - g)) := by
    simp only [log2]
    rw [show -(1 / (g ^ 2 * c * log 2) / P) = -(1 / (g ^ 2 * c) / P) / log 2 by field_simp]
    exact div_le_div_of_nonneg_right (k2.trans k) l.le
  linarith

set_option maxHeartbeats 4000000 in
/-- **Two-phase schedule.**  Weight `q` on private power for user 1, `1 - q` for user 2. -/
theorem corner_schedule {a b τ₁ τ₂ q : ℝ} (g0 : 0 < a ^ 2) (g1 : a ^ 2 < 1) (j0 : 0 < b ^ 2)
    (j1 : b ^ 2 < 1) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (q0 : 0 < q) (q1 : q < 1) :
    ∃ K : ℝ, ∀ᶠ P in atTop, Lp P +
      min (1 / 2 * log2 (τ₁ + a ^ 2 * τ₂) + (1 - q) * (1 / 2 * log2 (1 / a ^ 2)))
        (1 / 2 * log2 (τ₂ + b ^ 2 * τ₁) + q * (1 / 2 * log2 (1 / b ^ 2))) - K / P ≤
      sumHK a b (P * τ₁) (P * τ₂) := by
  have q1' : 0 < 1 - q := sub_pos.2 q1
  set g := a ^ 2 with hg
  set j := b ^ 2 with hj
  have L1 : 0 < τ₁ + g * τ₂ := by positivity
  have L2 : 0 < τ₂ + j * τ₁ := by positivity
  set ρ := min (1 / 2 * log2 (τ₁ + g * τ₂) + (1 - q) * (1 / 2 * log2 (1 / g)))
    (1 / 2 * log2 (τ₂ + j * τ₁) + q * (1 / 2 * log2 (1 / j))) with hρ
  -- choose the private fraction
  have tt : Tendsto (fun c : ℝ => 1 / 2 * -log2 c) (𝓝[>] 0) atTop := by
    have : (fun c : ℝ => 1 / 2 * -log2 c) = fun c => 1 / (2 * log 2) * -log c := by
      funext c; simp only [log2]; have := l2.ne'; field_simp
    rw [this]
    exact (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).const_mul_atTop
      (by have := l2; positivity)
  obtain ⟨c, c0, c1, c2, s1, s2, s3, s4, s5⟩ : ∃ c : ℝ, 0 < c ∧ c < τ₁ ∧ c < τ₂ ∧
      0 < 1 / 2 * log2 τ₁ + (1 - q) * (1 / 2 * -log2 c) ∧
      ρ < 1 / 2 * log2 τ₂ + q * (1 / 2 * -log2 c) ∧
      ρ < q * (1 / 2 * log2 (g * τ₂) + 1 / 2 * log2 τ₁) +
        (1 - q) * (1 / 2 * log2 τ₂ + 1 / 2 * log2 (j * τ₁)) + (1 / 2 * -log2 c) ∧
      ρ < q * (1 / 2 * log2 (τ₁ + g * τ₂) + 1 / 2 * log2 τ₁) +
        (1 - q) * (1 / 2 * log2 τ₁ + 1 / 2 * log2 (j * τ₁)) + (1 - q) * (1 / 2 * -log2 c) ∧
      2 * ρ < q * (1 / 2 * log2 τ₂ + 1 / 2 * log2 (g * τ₂)) +
        (1 - q) * (1 / 2 * log2 (τ₂ + j * τ₁) + 1 / 2 * log2 τ₂) + q * (1 / 2 * -log2 c) := by
    have ev (κ x y : ℝ) (hκ : 0 < κ) :
        ∀ᶠ c in 𝓝[>] (0 : ℝ), y < x + κ * (1 / 2 * -log2 c) := by
      filter_upwards [(tt.const_mul_atTop hκ).eventually_gt_atTop (y - x)] with c hc
      linarith
    refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT h₁, Ioo_mem_nhdsGT h₂,
      ev (1 - q) (1 / 2 * log2 τ₁) 0 q1', ev q (1 / 2 * log2 τ₂) ρ q0,
      ev 1 (q * (1 / 2 * log2 (g * τ₂) + 1 / 2 * log2 τ₁) +
        (1 - q) * (1 / 2 * log2 τ₂ + 1 / 2 * log2 (j * τ₁))) ρ one_pos,
      ev (1 - q) (q * (1 / 2 * log2 (τ₁ + g * τ₂) + 1 / 2 * log2 τ₁) +
        (1 - q) * (1 / 2 * log2 τ₁ + 1 / 2 * log2 (j * τ₁))) ρ q1',
      ev q (q * (1 / 2 * log2 τ₂ + 1 / 2 * log2 (g * τ₂)) +
        (1 - q) * (1 / 2 * log2 (τ₂ + j * τ₁) + 1 / 2 * log2 τ₂)) (2 * ρ) q0]
      with c h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2.2, h3.2, h4, h5, by linarith, h7, h8⟩
  -- lower bounds for the saturating terms
  have sat {α γ τ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (h : τ * γ ≤ γ * c + α * c) :
      1 / 2 * log2 τ + 1 / 2 * -log2 c ≤ cap (α / γ) := by
    have : τ / c ≤ 1 + α / γ := by
      rw [div_le_iff₀ c0]
      have : (1 + α / γ) * c = (γ * c + α * c) / γ := by field_simp
      rw [this, le_div_iff₀ hγ]; exact h
    have := log2_le (by positivity) this
    rw [log2_div' hτ c0] at this
    unfold cap; linarith
  have aux {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) (hx1 : x < 1) :
      τ * (x * c) ≤ x * c * c + τ * c := by
    have h' := mul_nonneg (sub_pos.2 hx1).le (mul_pos hτ c0).le
    have h'' := mul_pos (mul_pos hx c0) c0
    linarith
  have r1 : 1 / 2 * log2 τ₁ + 1 / 2 * -log2 c ≤ cap (τ₁ / (g * c)) :=
    sat h₁ (by positivity) (aux h₁ g0 g1)
  have r2 : 1 / 2 * log2 τ₂ + 1 / 2 * -log2 c ≤ cap (τ₂ / (j * c)) :=
    sat h₂ (by positivity) (aux h₂ j0 j1)
  have r3 : 1 / 2 * log2 τ₁ + 1 / 2 * -log2 c ≤ cap (j * (τ₁ - c) / (j * c)) :=
    sat h₁ (by positivity) (le_of_eq (by ring))
  have r4 : 1 / 2 * log2 τ₂ + 1 / 2 * -log2 c ≤ cap (g * (τ₂ - c) / (g * c)) :=
    sat h₂ (by positivity) (le_of_eq (by ring))
  have r5 : 1 / 2 * log2 τ₁ + 1 / 2 * -log2 c ≤ cap ((τ₁ + g * (τ₂ - c)) / (g * c)) :=
    r1.trans (cap_mono (by positivity) (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg g0.le (sub_nonneg.2 c2.le))) (by positivity)))
  have r6 : 1 / 2 * log2 τ₂ + 1 / 2 * -log2 c ≤ cap ((τ₂ + j * (τ₁ - c)) / (j * c)) :=
    r2.trans (cap_mono (by positivity) (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg j0.le (sub_nonneg.2 c1.le))) (by positivity)))
  have r7 : 1 / 2 * log2 (g * τ₂) ≤ 1 / 2 * log2 (c + g * τ₂) := by
    have := log2_le (show 0 < g * τ₂ by positivity) (show g * τ₂ ≤ c + g * τ₂ by linarith)
    linarith
  have r8 : 1 / 2 * log2 (j * τ₁) ≤ 1 / 2 * log2 (c + j * τ₁) := by
    have := log2_le (show 0 < j * τ₁ by positivity) (show j * τ₁ ≤ c + j * τ₁ by linarith)
    linarith
  -- limits of the elementary terms
  have gr {α : ℝ} (hα : 0 < α) :
      Tendsto (fun P => cap (α * P) - Lp P) atTop (𝓝 (1 / 2 * log2 α)) := by
    simpa only [div_one, add_zero] using cap_grow (N := 1) 0 hα one_pos
  have sg {α : ℝ} (hα : 0 ≤ α) := cap_sat (γ := g * c) hα (by positivity)
  have sj {α : ℝ} (hα : 0 ≤ α) := cap_sat (γ := j * c) hα (by positivity)
  have p1 : 0 ≤ τ₁ - c := by linarith
  have p2 : 0 ≤ τ₂ - c := by linarith
  set K := 1 / (g ^ 2 * c * log 2) + 1 / (j ^ 2 * c * log 2) with hK
  let R : ℝ → ℝ := fun P => Lp P + ρ - K / P
  have lR : Tendsto (fun P => R P - 1 * Lp P) atTop (𝓝 ρ) := by
    have := (tendsto_const_nhds (x := ρ)).sub (inv_lim K)
    rw [sub_zero] at this
    exact this.congr fun P => by simp only [R]; ring
  have lA₁ : Tendsto (fun P => q * cap (τ₁ * P) + (1 - q) * cap (τ₁ * P / (1 + g * c * P)) -
      q * Lp P) atTop (𝓝 (q * (1 / 2 * log2 τ₁) + (1 - q) * cap (τ₁ / (g * c)))) :=
    (((gr h₁).const_mul q).add ((sg h₁.le).const_mul (1 - q))).congr fun P => by ring
  have lA₂ : Tendsto (fun P => q * cap (τ₂ * P / (1 + j * c * P)) + (1 - q) * cap (τ₂ * P) -
      (1 - q) * Lp P) atTop (𝓝 (q * cap (τ₂ / (j * c)) + (1 - q) * (1 / 2 * log2 τ₂))) :=
    (((sj h₂.le).const_mul q).add ((gr h₂).const_mul (1 - q))).congr fun P => by ring
  have lS₃ : Tendsto (fun P => q * (cap ((c + g * τ₂) * P) +
      cap (j * (τ₁ - c) * P / (1 + j * c * P))) + (1 - q) * (cap (g * (τ₂ - c) * P / (1 + g * c * P)) +
      cap ((c + j * τ₁) * P)) - 1 * Lp P) atTop (𝓝 (q * (1 / 2 * log2 (c + g * τ₂) +
      cap (j * (τ₁ - c) / (j * c))) + (1 - q) * (cap (g * (τ₂ - c) / (g * c)) +
      1 / 2 * log2 (c + j * τ₁)))) :=
    ((((gr (by positivity)).add (sj (by positivity))).const_mul q).add
      (((sg (by positivity)).add (gr (by positivity))).const_mul (1 - q))).congr fun P => by ring
  have lD₁ : Tendsto (fun P => q * (cap ((τ₁ + g * τ₂) * P) + cap (c * P) +
      cap (j * (τ₁ - c) * P / (1 + j * c * P))) + (1 - q) *
      (cap ((τ₁ + g * (τ₂ - c)) * P / (1 + g * c * P)) + cap ((c + j * τ₁) * P)) -
      (1 + q) * Lp P) atTop (𝓝 (q * (1 / 2 * log2 (τ₁ + g * τ₂) + 1 / 2 * log2 c +
      cap (j * (τ₁ - c) / (j * c))) + (1 - q) * (cap ((τ₁ + g * (τ₂ - c)) / (g * c)) +
      1 / 2 * log2 (c + j * τ₁)))) :=
    (((((gr L1).add (gr c0)).add (sj (by positivity))).const_mul q).add
      (((sg (by positivity)).add (gr (by positivity))).const_mul (1 - q))).congr fun P => by ring
  have lD₂ : Tendsto (fun P => q * (cap ((τ₂ + j * (τ₁ - c)) * P / (1 + j * c * P)) +
      cap ((c + g * τ₂) * P)) + (1 - q) * (cap ((τ₂ + j * τ₁) * P) + cap (c * P) +
      cap (g * (τ₂ - c) * P / (1 + g * c * P))) - (2 - q) * Lp P) atTop
      (𝓝 (q * (cap ((τ₂ + j * (τ₁ - c)) / (j * c)) + 1 / 2 * log2 (c + g * τ₂)) + (1 - q) *
      (1 / 2 * log2 (τ₂ + j * τ₁) + 1 / 2 * log2 c + cap (g * (τ₂ - c) / (g * c))))) :=
    ((((sj (by positivity)).add (gr (by positivity))).const_mul q).add
      ((((gr L2).add (gr c0)).add (sg (by positivity))).const_mul (1 - q))).congr fun P => by ring
  have m {x y z : ℝ} (hz : 0 < z) (h : x ≤ y) := mul_le_mul_of_nonneg_left h hz.le
  have e1 := eventually_slack' (R := fun P => q * Lp P) lA₁
    (r := 0) (by simp) (by linarith only [s1, m q1' r1])
  have e2 := eventually_slack' (R := fun P => R P - q * Lp P) lA₂ (r := ρ)
    (lR.congr fun P => by ring) (by linarith only [s2, m q0 r2])
  have e3 := eventually_slack' (R := R) lS₃ lR
    (by linarith only [s3, m q0 r3, m q1' r4, m q0 r7, m q1' r8])
  have e4 := eventually_slack' (R := fun P => R P + q * Lp P) lD₁ (r := ρ)
    (lR.congr fun P => by ring) (by linarith only [s4, m q0 r3, m q1' r5, m q1' r8])
  have e5 := eventually_slack' (R := fun P => 2 * R P - q * Lp P) lD₂ (r := 2 * ρ)
    ((lR.const_mul 2).congr fun P => by ring) (by linarith only [s5, m q0 r6, m q1' r4, m q0 r7])
  have zer : Tendsto (fun P : ℝ => (0 : ℝ) - 0 * Lp P) atTop (𝓝 0) := by simp
  have e6 := eventually_slack (F := fun P => R P - q * Lp P) (c := 1 - q) (l := ρ)
    (lR.congr fun P => by ring) zer q1'
  refine ⟨K, ?_⟩
  filter_upwards [e1, e2, e3, e4, e5, e6, eventually_gt_atTop 0,
    Lp_tendsto.eventually_ge_atTop 0] with P k1 k2 k3 k4 k5 k6 hP hL
  have cP : 0 < c * P := by positivity
  have u1 : 0 ≤ P * τ₁ - c * P := by nlinarith
  have u2 : 0 ≤ P * τ₂ - c * P := by nlinarith
  have z0 : log2 1 = 0 := by simp [log2]
  have K1 : 1 / (g ^ 2 * c * log 2) / P ≤ K / P := div_le_div_of_nonneg_right
    (by rw [hK]; have := l2; exact le_add_of_nonneg_right (by positivity)) hP.le
  have K2 : 1 / (j ^ 2 * c * log 2) / P ≤ K / P := div_le_div_of_nonneg_right
    (by rw [hK]; have := l2; exact le_add_of_nonneg_left (by positivity)) hP.le
  have K0 : 0 ≤ K / P := le_trans (by have := l2; positivity) K1
  have low {L : ℝ} (hL : 0 < L) : Lp P + 1 / 2 * log2 L ≤ cap (L * P) := by
    rw [cap_sub_Lp hL hP]
    have := log2_le one_pos (show (1 : ℝ) ≤ 1 + 1 / (P * L) by
      have : 0 < 1 / (P * L) := by positivity
      linarith)
    linarith
  -- the two binding rows
  have b1 : R P ≤ q * (cap ((P * τ₁ - c * P + c * P + g * (P * τ₂)) / (1 + g * 0)) +
      cap (0 / (1 + j * (c * P)))) + (1 - q) * (cap ((P * τ₁ + 0 + g * (P * τ₂ - c * P)) /
      (1 + g * (c * P))) + cap (c * P / (1 + j * 0))) := by
    rw [phase_S1 g0 j0 u1 cP.le (by positivity) le_rfl,
      phase_S1 g0 j0 (by positivity) le_rfl u2 cP.le]
    have k := B0_corner g0 g1 c0 hP
    have e1 : B0 g (1 / (1 + j * (c * P))) (1 / (1 + g * 0)) = 1 := by simp [B0]
    have e2 : B0 g (1 / (1 + j * 0)) (1 / (1 + g * (c * P))) = B0 g 1 (1 / (1 + g * (c * P))) := by
      simp
    rw [e1, e2, z0, show P * τ₁ - c * P + c * P + g * (P * τ₂ + 0) = (τ₁ + g * τ₂) * P by ring,
      show P * τ₁ + 0 + g * (P * τ₂ - c * P + c * P) = (τ₁ + g * τ₂) * P by ring]
    have r := min_le_left (1 / 2 * log2 (τ₁ + g * τ₂) + (1 - q) * (1 / 2 * log2 (1 / g)))
      (1 / 2 * log2 (τ₂ + j * τ₁) + q * (1 / 2 * log2 (1 / j)))
    rw [← hρ] at r
    have w := m q1' k
    have w2 : (1 - q) * (1 / (g ^ 2 * c * log 2) / P) ≤ 1 / (g ^ 2 * c * log 2) / P :=
      mul_le_of_le_one_left (by have := l2; positivity) (by linarith)
    have w3 : 0 ≤ 1 / (g ^ 2 * c * log 2) / P := by have := l2; positivity
    have lw := low L1
    simp only [R]
    linarith only [lw, r, w, w2, w3, K1, K0]
  have b2 : R P ≤ q * (cap (c * P / (1 + g * 0)) + cap ((P * τ₂ + 0 + j * (P * τ₁ - c * P)) /
      (1 + j * (c * P)))) + (1 - q) * (cap (0 / (1 + g * (c * P))) +
      cap ((P * τ₂ - c * P + c * P + j * (P * τ₁)) / (1 + j * 0))) := by
    rw [phase_S2 g0 j0 u1 cP.le (by positivity) le_rfl,
      phase_S2 g0 j0 (by positivity) le_rfl u2 cP.le]
    have k := B0_corner j0 j1 c0 hP
    have e1 : A0 j (1 / (1 + j * (c * P))) (1 / (1 + g * 0)) = B0 j 1 (1 / (1 + j * (c * P))) := by
      rw [A0_eq_B0]; simp
    have e2 : A0 j (1 / (1 + j * 0)) (1 / (1 + g * (c * P))) = 1 := by simp [A0]
    rw [e1, e2, z0, show P * τ₂ + 0 + j * (P * τ₁ - c * P + c * P) = (τ₂ + j * τ₁) * P by ring,
      show P * τ₂ - c * P + c * P + j * (P * τ₁ + 0) = (τ₂ + j * τ₁) * P by ring]
    have r := min_le_right (1 / 2 * log2 (τ₁ + g * τ₂) + (1 - q) * (1 / 2 * log2 (1 / g)))
      (1 / 2 * log2 (τ₂ + j * τ₁) + q * (1 / 2 * log2 (1 / j)))
    rw [← hρ] at r
    have w := m q0 k
    have w2 : q * (1 / (j ^ 2 * c * log 2) / P) ≤ 1 / (j ^ 2 * c * log 2) / P :=
      mul_le_of_le_one_left (by have := l2; positivity) q1.le
    have w3 : 0 ≤ 1 / (j ^ 2 * c * log 2) / P := by have := l2; positivity
    have lw := low L2
    simp only [R]
    linarith only [lw, r, w, w2, w3, K2, K0]
  have o1 : cap ((P * τ₁ - c * P + c * P + g * (P * τ₂)) / (1 + g * 0)) = cap ((τ₁ + g * τ₂) * P) :=
    congrArg cap (by rw [mul_zero, add_zero, div_one]; ring)
  have o2 : cap (c * P / (1 + g * 0)) = cap (c * P) :=
    congrArg cap (by rw [mul_zero, add_zero, div_one])
  have o3 : cap ((0 + j * (P * τ₁ - c * P)) / (1 + j * (c * P))) = cap (j * (τ₁ - c) * P / (1 + j * c * P)) :=
    congrArg cap (by congr 1 <;> ring)
  have o4 : cap ((P * τ₁ + 0 + g * (P * τ₂ - c * P)) / (1 + g * (c * P))) = cap ((τ₁ + g * (τ₂ - c)) * P / (1 + g * c * P)) :=
    congrArg cap (by congr 1 <;> ring)
  have o5 : cap (0 / (1 + g * (c * P))) = 0 := by rw [zero_div, cap_zero]
  have o6 : cap ((c * P + j * (P * τ₁)) / (1 + j * 0)) = cap ((c + j * τ₁) * P) :=
    congrArg cap (by rw [mul_zero, add_zero, div_one]; ring)
  have r1' : cap ((P * τ₂ + 0 + j * (P * τ₁ - c * P)) / (1 + j * (c * P))) = cap ((τ₂ + j * (τ₁ - c)) * P / (1 + j * c * P)) :=
    congrArg cap (by congr 1 <;> ring)
  have r2' : cap (0 / (1 + j * (c * P))) = 0 := by rw [zero_div, cap_zero]
  have r3' : cap ((c * P + g * (P * τ₂)) / (1 + g * 0)) = cap ((c + g * τ₂) * P) :=
    congrArg cap (by rw [mul_zero, add_zero, div_one]; ring)
  have r4' : cap ((P * τ₂ - c * P + c * P + j * (P * τ₁)) / (1 + j * 0)) = cap ((τ₂ + j * τ₁) * P) :=
    congrArg cap (by rw [mul_zero, add_zero, div_one]; ring)
  have r5' : cap (c * P / (1 + j * 0)) = cap (c * P) :=
    congrArg cap (by rw [mul_zero, add_zero, div_one])
  have r6' : cap ((0 + g * (P * τ₂ - c * P)) / (1 + g * (c * P))) = cap (g * (τ₂ - c) * P / (1 + g * c * P)) :=
    congrArg cap (by congr 1 <;> ring)
  have mem : InGaussianHKRegion a b (P * τ₁) (P * τ₂) (q * Lp P) (R P - q * Lp P) := by
    refine two_phase_mem (q := q) (c₁ := P * τ₁ - c * P) (u₁ := c * P) (d₁ := P * τ₂) (v₁ := 0)
      (c₂ := P * τ₁) (u₂ := 0) (d₂ := P * τ₂ - c * P) (v₂ := c * P) (mul_nonneg q0.le hL) k6 q0.le
      q1.le ⟨u1, cP.le, by positivity, le_rfl⟩ ⟨by positivity, le_rfl, u2, cP.le⟩
      (le_of_eq (by ring)) (le_of_eq (by ring)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine k1.trans (le_of_eq ?_)
      rw [← hg]; congr 3 <;> ring
    · refine k2.trans (le_of_eq ?_)
      rw [← hj]; congr 3 <;> ring
    · rw [add_sub_cancel]; exact b1
    · rw [add_sub_cancel]; exact b2
    · rw [add_sub_cancel]
      refine k3.trans (le_of_eq ?_)
      rw [← hg, ← hj]; congr 4 <;> ring
    · rw [← hg, ← hj, o1, o2, o3, o4, o5, o6]
      linarith only [k4]
    · rw [← hg, ← hj, r1', r2', r3', r4', r5', r6']
      linarith only [k5]
  have := le_sumHK mem
  rw [add_sub_cancel] at this
  exact this

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end

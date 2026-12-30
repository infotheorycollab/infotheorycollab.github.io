import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Strict
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The numerical inequalities of the table, by rational arithmetic. Square roots are bounded by
rationals, `ln z ≤ z - 1` bounds the logarithms in `r`, and a partial sum of the artanh series
bounds the logarithm in `G` from below. -/

open Real

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- A certified row: the design is admissible, violates the master inequality at `x`, and the gap
`g` in bits is at most `x/ln 2`. -/
structure Row (s : ℝ) (D : Design) (x g : ℝ) : Prop where
  adm : D.Adm
  viol : D.r s x < Gf s x / (2 * D.K)
  gap : g ≤ x / Real.log 2

/-- Partial sum of the artanh series at `(ρ-1)/(ρ+1)`, a lower bound for `½ ln ρ`. -/
lemma half_log_ge {ρ : ℝ} (h : 1 ≤ ρ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((ρ - 1) / (ρ + 1)) ^ (2 * i + 1) / (2 * i + 1) ≤
      1 / 2 * Real.log ρ := by
  have h0 : 0 < ρ + 1 := by linarith
  have h1 := Real.sum_range_le_log_div (x := (ρ - 1) / (ρ + 1))
    (div_nonneg (by linarith) h0.le) ((div_lt_one h0).mpr (by linarith)) N
  have h2 : (1 + (ρ - 1) / (ρ + 1)) / (1 - (ρ - 1) / (ρ + 1)) = ρ := by
    field_simp; ring
  rwa [h2] at h1

/-- Rational data from which a row follows. -/
structure Cert (s γ β t μ x g k th q1 q2 w : ℝ) (p N : ℕ) : Prop where
  hs : 0 < s
  hγ : 0 < γ
  hβ : 0 ≤ β
  hβ1 : β ≤ 1
  hβγ : 2 * β * γ ≤ 1
  ht : 0 < t
  hx : 0 < x
  hk : 0 ≤ k
  hk2 : s * (1 + s) * (2 * x) ≤ k ^ 2
  hth : 0 ≤ th
  hth2 : 2 * x ≤ th ^ 2
  hth3 : th < 1 / 2
  hq1 : 0 ≤ q1
  hq12 : 4 * x ≤ q1 ^ 2
  hq2 : 0 ≤ q2
  hq22 : 4 * x * (th + 1 / (1 - 2 * th)) ≤ q2 ^ 2
  hw1 : (1 - μ * (1 + t * γ)) * (-β - μ * (1 - β * (t * γ))) ≤ w
  hw2 : -w ≤ (1 - μ * (1 + t * γ)) * (-β - μ * (1 - β * (t * γ)))
  ha : (1 + t * γ * (1 - β) / 2) ^ 2 ≤ 1 + t ^ 2 * γ
  hρ : 1 ≤ (1 + s) ^ 2 / (1 + 2 * s + 2 * k) / 2 ^ p
  hg : g * 0.6931471808 ≤ x
  main : (x + 1 / 2 * (((1 - μ * (t * γ)) ^ 2 + μ ^ 2 * γ + γ * ((1 - μ * (1 + t * γ)) ^ 2 +
      (-β - μ * (1 - β * (t * γ))) ^ 2) * s + 2 * (γ * w) * k) *
      (((1 - β * (t * γ)) ^ 2 * s + (1 + t ^ 2 * γ)) / (1 + s)) - 1) +
      (t * γ) ^ 2 * (1 + β) ^ 2 * (s + k) / (4 * (1 + t ^ 2 * γ)) +
      (q1 + 2 * x + q2 + 2 * (2 * x))) * (2 * (1 + (1 - 2 * β * γ) / (γ * (1 + β) ^ 2))) <
    p * (0.6931471803 / 2) + ∑ i ∈ Finset.range N,
      (((1 + s) ^ 2 / (1 + 2 * s + 2 * k) / 2 ^ p - 1) /
        ((1 + s) ^ 2 / (1 + 2 * s + 2 * k) / 2 ^ p + 1)) ^ (2 * i + 1) / (2 * i + 1) - 2 * x

theorem Cert.row {s γ β t μ x g k th q1 q2 w : ℝ} {p N : ℕ}
    (c : Cert s γ β t μ x g k th q1 q2 w p N) : Row s ⟨γ, β, t, μ, √(2 * x)⟩ x g := by
  obtain ⟨hs, hγ, hβ, hβ1, hβγ, ht, hx, hk, hk2, hth, hth2, hth3, hq1, hq12, hq2, hq22, hw1, hw2,
    ha, hρ, hg, main⟩ := c
  set D : Design := ⟨γ, β, t, μ, √(2 * x)⟩ with hD
  have sγ : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hom : D.om = t * γ := rfl
  have hv : D.v = 1 + t ^ 2 * γ := by
    simp only [hD, Design.v, Design.lam]; rw [mul_pow, sγ]
  have hv0 : 0 < 1 + t ^ 2 * γ := by positivity
  have hθ0 : 0 < √(2 * x) := Real.sqrt_pos.mpr (by linarith)
  have hθt : √(2 * x) ≤ th := Real.sqrt_le_iff.mpr ⟨hth, hth2⟩
  have hsqθ : √(2 * x) ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
  have hadm : D.Adm := by
    refine ⟨hγ, hβ, hβγ, hθ0, lt_of_le_of_lt hθt hth3, ?_, ?_⟩
    · unfold Design.a
      rw [hv, hom]
      have h1 : 0 ≤ t * γ * (1 - β) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 < 1 + t * γ * (1 - D.β) / 2 := by change 0 < 1 + t * γ * (1 - β) / 2; linarith
      positivity
    · unfold Design.a
      rw [hv, hom, div_le_one (Real.sqrt_pos.mpr hv0)]
      exact Real.le_sqrt_of_sq_le ha
  have hK : D.K = 1 + (1 - 2 * β * γ) / (γ * (1 + β) ^ 2) := rfl
  have hK0 := D.K_pos hadm
  refine ⟨hadm, ?_, ?_⟩
  · -- the correlation radius
    have hkap : kap s x ≤ k := by
      unfold kap
      refine Real.sqrt_le_iff.mpr ⟨hk, le_trans ?_ hk2⟩
      have h1 := Real.add_one_le_exp (-2 * x)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hk0 := kap_nonneg s x
    -- the output second moment
    have hu : D.u s x ≤ (1 - μ * (t * γ)) ^ 2 + μ ^ 2 * γ + γ * ((1 - μ * (1 + t * γ)) ^ 2 +
        (-β - μ * (1 - β * (t * γ))) ^ 2) * s + 2 * (γ * w) * k := by
      have e1 : D.al * D.lam = μ * (t * γ) := by
        simp only [hD, Design.al, Design.lam]
        calc μ * √γ * (t * √γ) = μ * t * √γ ^ 2 := by ring
          _ = _ := by rw [sγ]; ring
      have e2 : D.al ^ 2 = μ ^ 2 * γ := by simp only [hD, Design.al]; rw [mul_pow, sγ]
      have e3 : D.cA = √γ * (1 - μ * (1 + t * γ)) := by
        simp only [hD, Design.cA, Design.al, Design.om]; ring
      have e4 : D.cB = √γ * (-β - μ * (1 - β * (t * γ))) := by
        simp only [hD, Design.cB, Design.al, Design.om]; ring
      have e5 : D.cA * D.cB = γ * ((1 - μ * (1 + t * γ)) * (-β - μ * (1 - β * (t * γ)))) := by
        rw [e3, e4]
        calc _ = √γ ^ 2 * ((1 - μ * (1 + t * γ)) * (-β - μ * (1 - β * (t * γ)))) := by ring
          _ = _ := by rw [sγ]
      have e6 : |D.cA * D.cB| ≤ γ * w := by
        rw [e5, abs_mul, abs_of_pos hγ]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hw2, hw1⟩) hγ.le
      have e7 : 2 * |D.cA * D.cB| * kap s x ≤ 2 * (γ * w) * k :=
        mul_le_mul (by linarith) hkap hk0 (by linarith [abs_nonneg (D.cA * D.cB)])
      unfold Design.u
      rw [e1, e2, e3, e4, mul_pow, mul_pow, sγ]
      rw [e3, e4] at e7
      linarith
    have hL : D.Lf s = ((1 - β * (t * γ)) ^ 2 * s + (1 + t ^ 2 * γ)) / (1 + s) := by
      unfold Design.Lf; rw [hv]; rfl
    have hL0 := D.Lf_pos hs
    have h1 : Real.log (D.u s x * D.Lf s) ≤ ((1 - μ * (t * γ)) ^ 2 + μ ^ 2 * γ +
        γ * ((1 - μ * (1 + t * γ)) ^ 2 + (-β - μ * (1 - β * (t * γ))) ^ 2) * s +
        2 * (γ * w) * k) * (((1 - β * (t * γ)) ^ 2 * s + (1 + t ^ 2 * γ)) / (1 + s)) - 1 := by
      refine (Real.log_le_sub_one_of_pos (mul_pos (D.u_pos hs) hL0)).trans ?_
      rw [← hL]
      have := mul_le_mul_of_nonneg_right hu hL0.le
      linarith
    have h2 : D.om ^ 2 * (1 + D.β) ^ 2 * (s + kap s x) / (4 * D.v) ≤
        (t * γ) ^ 2 * (1 + β) ^ 2 * (s + k) / (4 * (1 + t ^ 2 * γ)) := by
      rw [hv, hom]
      change (t * γ) ^ 2 * (1 + β) ^ 2 * (s + kap s x) / _ ≤ _
      gcongr
    -- the noise replacement term
    have h1t : 0 < 1 - 2 * th := by linarith
    have h1θ : 0 < 1 - 2 * √(2 * x) := by linarith
    have hsig : sig2 √(2 * x) (2 * x) ≤ th + 1 / (1 - 2 * th) := by
      have l1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1θ)
      rw [Real.log_inv] at l1
      have l2 : (1 - 2 * √(2 * x))⁻¹ - 1 = 2 * √(2 * x) * (1 / (1 - 2 * √(2 * x))) := by
        field_simp; ring
      have l3 : 1 / (1 - 2 * √(2 * x)) ≤ 1 / (1 - 2 * th) :=
        one_div_le_one_div_of_le h1t (by linarith)
      have l4 : sig2 √(2 * x) (2 * x) ≤ √(2 * x) + 1 / (1 - 2 * √(2 * x)) := by
        unfold sig2
        rw [div_le_iff₀ hθ0]
        have : (√(2 * x) + 1 / (1 - 2 * √(2 * x))) * √(2 * x) =
            √(2 * x) ^ 2 + √(2 * x) * (1 / (1 - 2 * √(2 * x))) := by ring
        rw [this, hsqθ]
        linarith
      linarith
    have hR : Rth D.θ (2 * x) ≤ q1 + 2 * x + q2 + 2 * (2 * x) := by
      change Rth √(2 * x) (2 * x) ≤ _
      have r1 : √(2 * (2 * x)) ≤ q1 := Real.sqrt_le_iff.mpr ⟨hq1, by linarith⟩
      have r2 : √(2 * (2 * x) * sig2 √(2 * x) (2 * x)) ≤ q2 := by
        refine Real.sqrt_le_iff.mpr ⟨hq2, le_trans ?_ hq22⟩
        have := mul_le_mul_of_nonneg_left hsig (by linarith : 0 ≤ 4 * x)
        linarith
      unfold Rth; linarith
    -- the left side
    set ρ := (1 + s) ^ 2 / (1 + 2 * s + 2 * k) / 2 ^ p with hρd
    have hB : 0 < 1 + 2 * s + 2 * k := by linarith
    have hG : p * (0.6931471803 / 2) + ∑ i ∈ Finset.range N,
        ((ρ - 1) / (ρ + 1)) ^ (2 * i + 1) / (2 * i + 1) - 2 * x ≤ Gf s x := by
      have g1 := half_log_ge hρ N
      have g2 : Real.log ρ = 2 * Real.log (1 + s) - Real.log (1 + 2 * s + 2 * k) -
          p * Real.log 2 := by
        rw [hρd, Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) hB.ne', Real.log_pow, Real.log_pow]
        push_cast; ring
      have g3 : Real.log (1 + (2 * s + 2 * kap s x)) ≤ Real.log (1 + 2 * s + 2 * k) :=
        Real.log_le_log (by linarith) (by linarith)
      have g4 : (p : ℝ) * 0.6931471803 ≤ p * Real.log 2 :=
        mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg p)
      unfold Gf Cap
      linarith
    rw [lt_div_iff₀ (by linarith)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by linarith)) (main.trans_le hG)
    unfold Design.r
    linarith
  · rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    rcases le_total 0 g with h | h
    · exact (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h).trans hg
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.log_nonneg (by norm_num))).trans hx.le

/-- Row `S = 1/10` of the table. -/
theorem rowTenth : Row (1/10) ⟨0.0346518792, 0.0213589921, 1.07742122, 0.944979566, √(2 * (793/10^13))⟩ (793/10^13) (1.1440/10^10) :=
  Cert.row (k := 41768410/10^13) (th := 12593650/10^12) (q1 := 17810110/10^12) (q2 := 17810446/10^12) (w := 19060585/10^9)
    (p := 0) (N := 2) (by constructor <;> norm_num [Finset.sum_range_succ])

/-- Row `S = 1/2` of the table. -/
theorem rowHalf : Row (1/2) ⟨0.0585038105, 0.06816555, 1.40844706, 0.872400373, √(2 * (464/10^10))⟩ (464/10^10) (6.6941/10^8) :=
  Cert.row (k := 26381812/10^11) (th := 30463093/10^11) (q1 := 43081319/10^11) (q2 := 43101008/10^11) (w := 52129925/10^9)
    (p := 0) (N := 3) (by constructor <;> norm_num [Finset.sum_range_succ])

/-- Row `S = 1` of the table. -/
theorem rowOne : Row (1) ⟨0.0440952404, 0.090345525, 1.8450257, 0.858588594, √(2 * (158/10^9))⟩ (158/10^9) (2.2794/10^7) :=
  Cert.row (k := 79498428/10^11) (th := 56213878/10^11) (q1 := 79498428/10^11) (q2 := 79565484/10^11) (w := 67453502/10^9)
    (p := 0) (N := 3) (by constructor <;> norm_num [Finset.sum_range_succ])

/-- Row `S = 3` of the table. -/
theorem rowThree : Row (3) ⟨0.0112592644, 0.0889343773, 3.71185311, 0.889550148, √(2 * (849/10^10))⟩ (849/10^10) (1.2248/10^7) :=
  Cert.row (k := 14274453/10^10) (th := 41206796/10^11) (q1 := 58275210/10^11) (q2 := 58311238/10^11) (w := 71454350/10^9)
    (p := 1) (N := 3) (by constructor <;> norm_num [Finset.sum_range_succ])

/-- Row `S = 10` of the table. -/
theorem rowTen : Row (10) ⟨0.000864191606, 0.0508413368, 10.5266931, 0.945502278, √(2 * (221/10^11))⟩ (221/10^11) (3.1883/10^9) :=
  Cert.row (k := 69728044/10^11) (th := 66483081/10^12) (q1 := 94021275/10^12) (q2 := 94030651/10^12) (w := 45708527/10^9)
    (p := 2) (N := 3) (by constructor <;> norm_num [Finset.sum_range_succ])

/-- Row `S = 100` of the table. -/
theorem rowHundred : Row (100) ⟨0.00000200207794, 0.010116577, 100.017596, 0.989885417, √(2 * (591/10^16))⟩ (591/10^16) (8.5263/10^14) :=
  Cert.row (k := 34551701/10^12) (th := 34380227/10^14) (q1 := 48620984/10^14) (q2 := 48621009/10^14) (w := 99163653/10^10)
    (p := 5) (N := 4) (by constructor <;> norm_num [Finset.sum_range_succ])


/-- An entry of the table. -/
structure Entry where
  /-- signal-to-noise ratio -/
  S : ℝ
  γ : ℝ
  β : ℝ
  t : ℝ
  μ : ℝ
  /-- certified deficit `x⋆` in nats -/
  x : ℝ
  /-- gap in bits -/
  g : ℝ

/-- The table of certified gaps. -/
noncomputable def table : List Entry :=
  [ ⟨1/10, 0.0346518792, 0.0213589921, 1.07742122, 0.944979566, 793/10^13, 1.1440/10^10⟩,
    ⟨1/2, 0.0585038105, 0.06816555, 1.40844706, 0.872400373, 464/10^10, 6.6941/10^8⟩,
    ⟨1, 0.0440952404, 0.090345525, 1.8450257, 0.858588594, 158/10^9, 2.2794/10^7⟩,
    ⟨3, 0.0112592644, 0.0889343773, 3.71185311, 0.889550148, 849/10^10, 1.2248/10^7⟩,
    ⟨10, 0.000864191606, 0.0508413368, 10.5266931, 0.945502278, 221/10^11, 3.1883/10^9⟩,
    ⟨100, 0.00000200207794, 0.010116577, 100.017596, 0.989885417, 591/10^16, 8.5263/10^14⟩ ]

theorem table_rows : ∀ e ∈ table, 0 < e.S ∧ Row e.S ⟨e.γ, e.β, e.t, e.μ, √(2 * e.x)⟩ e.x e.g := by
  intro e he
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, rowTenth⟩
  · exact ⟨by norm_num, rowHalf⟩
  · exact ⟨by norm_num, rowOne⟩
  · exact ⟨by norm_num, rowThree⟩
  · exact ⟨by norm_num, rowTen⟩
  · exact ⟨by norm_num, rowHundred⟩

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse

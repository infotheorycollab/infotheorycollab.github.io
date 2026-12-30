import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.LocalTransport
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Lemma1dLower
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.NearEq

/-!
# Lemma 9 (local transport), complete statement

For every `η ∈ (0,1]` there is `C_η` such that for every law of `(Y₀,Y₁,Y₂) ∈ {0,1}³`,
`δ_Y ≤ (1+η) √(I_r/(2K)) + s|t|/√2 + C_η (I_r + t²)`, with `I_r = I(Y₁;Y₂)` in bits.
Parts (i)–(ii) are `local_transport_ii`; (iii) uses `near_eq` with the lower bound of Lemma 1(d)
(`mi_lower`) and its Pinsker form (`mi_pinsker`); (iv) is the far-from-equilibrium case.
Explicit choice: `ε_η = (η/600)⁴` and `C_η = 1/s² + 2 + s/(2 ε_η)`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- The law of `(Y₁, Y₂)` under a law `p` of `(Y₀, Y₁, Y₂)`. -/
def r12 (p : Bool → Bool → Bool → ℝ) (x : Bool × Bool) : ℝ := ∑ a, p a x.1 x.2

section
variable (p : Bool → Bool → Bool → ℝ)

lemma r12_isLaw (hp : ∀ a b e, 0 ≤ p a b e) (hsum : triE p (fun _ _ _ => 1) = 1) :
    IsLaw (r12 p) := by
  refine ⟨fun x => Finset.sum_nonneg fun a _ => hp _ _ _, ?_⟩
  rw [sum_bb]; simp only [r12, Fintype.sum_bool]
  simp only [triE, Fintype.sum_bool, mul_one] at hsum
  linarith

lemma triE_m1 : triE p (fun _ y₁ _ => bv y₁) = mA (r12 p) true := by
  simp only [triE, mA, r12, bv, Fintype.sum_bool]; norm_num; try ring

lemma triE_m2 : triE p (fun _ _ y₂ => bv y₂) = mB (r12 p) true := by
  simp only [triE, mB, r12, bv, Fintype.sum_bool]; norm_num; try ring

lemma triE_c : triE p (fun _ y₁ y₂ => bv y₁ * bv y₂) = r12 p (true, true) := by
  simp only [triE, r12, bv, Fintype.sum_bool]; norm_num; try ring

lemma mA_r12_false (hsum : triE p (fun _ _ _ => 1) = 1) :
    mA (r12 p) false = 1 - mA (r12 p) true := by
  simp only [triE, Fintype.sum_bool, mul_one] at hsum
  simp only [mA, r12, Fintype.sum_bool]; linarith

lemma mB_r12_false (hsum : triE p (fun _ _ _ => 1) = 1) :
    mB (r12 p) false = 1 - mB (r12 p) true := by
  simp only [triE, Fintype.sum_bool, mul_one] at hsum
  simp only [mB, r12, Fintype.sum_bool]; linarith

lemma dY_nonneg (hp : ∀ a b e, 0 ≤ p a b e) :
    0 ≤ triE p (fun y₀ y₁ y₂ => ind y₀ y₁ + ind y₀ y₂) := by
  unfold triE
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun e _ => ?_
  refine mul_nonneg (hp _ _ _) ?_
  dsimp only; unfold ind; split_ifs <;> norm_num

end

/-- Reduced-case bounds from the transport bounds (i): if `δ ≥ 0`, `δ ≤ c - s u + u² - y²`,
`δ ≤ u - t` and `u ≤ s/2`, then `|u| ≤ 2|c|/s + |t|` and `y² ≤ |c| + s|u| + u²`. -/
lemma reduced_bounds (δ c u y t : ℝ) (hu : u ≤ sC / 2) (hδ0 : 0 ≤ δ)
    (h1 : δ ≤ c - sC * u + u ^ 2 - y ^ 2) (h2 : δ ≤ u - t) :
    |u| ≤ 2 * |c| / sC + |t| ∧ y ^ 2 ≤ |c| + sC * |u| + u ^ 2 := by
  have hs := sC_pos
  have huc : u * (sC - u) ≤ c := by nlinarith [sq_nonneg y]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 u with h | h
    · have : u * (sC / 2) ≤ c := by nlinarith
      have hu' : u ≤ 2 * |c| / sC := by
        rw [le_div_iff₀ hs]; nlinarith [le_abs_self c]
      rw [abs_of_nonneg h]; linarith [abs_nonneg t]
    · rw [abs_of_neg h]
      have : -t ≤ |t| := neg_le_abs t
      have : 0 ≤ 2 * |c| / sC := by positivity
      linarith
  · have : -(sC * u) ≤ sC * |u| := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs u) hs.le
    linarith [le_abs_self c]

/-- From the reduced-case bounds and `|c|, |t| ≤ e₀ = (η/600)²`: `|u| + |y| ≤ η/80`. -/
lemma rho_small (η c u y t : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hc : |c| ≤ (η / 600) ^ 2) (ht : |t| ≤ (η / 600) ^ 2)
    (hu : |u| ≤ 2 * |c| / sC + |t|) (hy : y ^ 2 ≤ |c| + sC * |u| + u ^ 2) :
    |u| + |y| ≤ η / 80 := by
  have hs := sC_bounds
  have hs0 := sC_pos
  set e := (η / 600) ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ η / 360000 := by rw [he]; nlinarith
  have hu6 : |u| ≤ 6 * e := by
    have : 2 * |c| / sC ≤ 5 * e := by
      rw [div_le_iff₀ hs0]; nlinarith [abs_nonneg c]
    linarith
  have hu2 : u ^ 2 ≤ 36 * e ^ 2 := by
    rw [← sq_abs]; have := abs_nonneg u
    nlinarith
  have he2 : e ^ 2 ≤ e := by
    have : e ≤ 1 := by linarith
    nlinarith
  have hy2 : y ^ 2 ≤ 40 * e := by nlinarith [abs_nonneg u]
  have hy2' : y ^ 2 ≤ (η / 90) ^ 2 := by
    have : 40 * e ≤ (η / 90) ^ 2 := by rw [he]; nlinarith
    linarith
  have hyabs : |y| ≤ η / 90 := by
    exact abs_le_of_sq_le_sq hy2' (by positivity)
  have : 6 * e ≤ η / 720 := by linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- **Lemma 9 (local transport).** For every `η ∈ (0,1]` there is `C ≥ 0` such that for every law
`p` of `(Y₀, Y₁, Y₂)` on `{0,1}³`,
`δ_Y ≤ (1+η) √(I_r/(2K)) + s|t|/√2 + C (I_r + t²)`, with `I_r = I(Y₁;Y₂)` in bits
(`MI` is in nats), `t = P(Y₀=1) - 1/2` and `δ_Y = (s - P(Y₀≠Y₁) - P(Y₀≠Y₂))/2`. -/
theorem local_transport (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Bool → Bool → Bool → ℝ, (∀ a b e, 0 ≤ p a b e) →
      triE p (fun _ _ _ => 1) = 1 →
      (sC - triE p (fun y₀ y₁ y₂ => ind y₀ y₁ + ind y₀ y₂)) / 2
        ≤ (1 + η) * Real.sqrt (MI (r12 p) / Real.log 2 / (2 * KC))
          + sC * |triE p (fun y₀ _ _ => bv y₀) - 1 / 2| / Real.sqrt 2
          + C * (MI (r12 p) / Real.log 2 + (triE p (fun y₀ _ _ => bv y₀) - 1 / 2) ^ 2) := by
  have hs := sC_bounds
  have hs0 := sC_pos
  have hq := qC_bounds
  have hq0 := qC_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set e0 := (η / 600) ^ 2 with he0
  set ε := e0 ^ 2 with hε
  have he0p : 0 < e0 := by positivity
  have hεp : 0 < ε := by positivity
  refine ⟨1 / sC ^ 2 + 2 + sC / (2 * ε), by positivity, ?_⟩
  intro p hp hsum
  have hii := local_transport_ii p hp hsum
  dsimp only at hii
  obtain ⟨⟨b1, b2, b3⟩, hii⟩ := hii
  simp only [triE_m1, triE_m2, triE_c] at b1 b2 b3 hii
  set m1 := mA (r12 p) true with hm1
  set m2 := mB (r12 p) true with hm2
  set t := triE p (fun y₀ _ _ => bv y₀) - 1 / 2 with ht
  set c := r12 p (true, true) - m1 * m2 with hc
  set dY := triE p (fun y₀ y₁ y₂ => ind y₀ y₁ + ind y₀ y₂) with hdY
  set I := MI (r12 p) with hI
  have hrl := r12_isLaw p hp hsum
  have hI0 : 0 ≤ I := MI_nonneg _ hrl
  have hpin : 8 * c ^ 2 ≤ I := mi_pinsker _ hrl
  have hdY0 : 0 ≤ dY := dY_nonneg p hp
  set C := 1 / sC ^ 2 + 2 + sC / (2 * ε) with hC
  set Ir := I / Real.log 2 with hIr
  have hIr0 : 0 ≤ Ir := div_nonneg hI0 hl.le
  have hIIr : I ≤ Ir := by
    rw [hIr, le_div_iff₀ hl]
    have := mul_le_mul_of_nonneg_left hl1.le hI0
    linarith only [this]
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  have hK : Ir / (2 * KC) = qC ^ 2 * (I / 2) := by
    rw [hIr]; unfold KC; field_simp
  have hRHS0 : 0 ≤ (1 + η) * Real.sqrt (Ir / (2 * KC)) + sC * |t| / Real.sqrt 2 := by positivity
  have hC0 : 0 ≤ C * (Ir + t ^ 2) := by positivity
  set δ := (sC - dY) / 2 with hδ
  rcases lt_or_ge δ 0 with hneg | hδ0
  · linarith
  rcases le_or_gt (Ir + t ^ 2) ε with hnear | hfar
  swap
  · -- (iv) far from equilibrium
    have h1 : δ ≤ sC / 2 := by rw [hδ]; linarith
    have h2 : sC / 2 ≤ sC / (2 * ε) * (Ir + t ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hfar.le hs0.le
      linarith only [this]
    have h3 : sC / (2 * ε) * (Ir + t ^ 2) ≤ C * (Ir + t ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; have : 0 ≤ 1 / sC ^ 2 := by positivity
                                     linarith) (by positivity)
    linarith
  -- (iii) near equilibrium
  have hIe : I ≤ ε := by linarith only [hIIr, hnear, sq_nonneg t]
  have hce : |c| ≤ e0 := by
    have : c ^ 2 ≤ e0 ^ 2 := by rw [← hε]; linarith only [hpin, hIe, sq_nonneg c]
    exact abs_le_of_sq_le_sq this he0p.le
  have hte : |t| ≤ e0 := by
    have : t ^ 2 ≤ e0 ^ 2 := by rw [← hε]; linarith only [hnear, hIr0]
    exact abs_le_of_sq_le_sq this he0p.le
  have hcq : |c| ≤ η * qC ^ 2 / 44 := by
    have h1 : e0 ≤ η / 360000 := by
      rw [he0]; have h := mul_le_mul_of_nonneg_left hη1 hη0.le; linarith only [h]
    have hq2 : (0.0857 : ℝ) ≤ qC ^ 2 := by nlinarith only [hq.1]
    have h2 := mul_le_mul_of_nonneg_left hq2 hη0.le
    linarith only [hce, h1, h2, hη0]
  have hmA0 := mA_r12_false p hsum
  have hmB0 := mB_r12_false p hsum
  rw [← hm1] at hmA0
  rw [← hm2] at hmB0
  have hS : ∑ x : Bool × Bool, 1 / (mA (r12 p) x.1 * mB (r12 p) x.2) ^ 2
      = 1 / (m1 * m2) ^ 2 + 1 / (m1 * (1 - m2)) ^ 2 + 1 / ((1 - m1) * m2) ^ 2
        + 1 / ((1 - m1) * (1 - m2)) ^ 2 := by
    rw [sum_bb]; simp only; rw [hmA0, hmB0]
  -- the sharp covariance bound `c² ≤ (1+η)² q² I`
  have hcI : c ^ 2 ≤ (1 + η) ^ 2 * qC ^ 2 * I := by
    set u := (m1 + m2) / 2 - qC with hu
    set y := (m1 - m2) / 2 with hy
    rcases le_or_gt u (sC / 2) with hu2 | hu2
    · obtain ⟨hU, hY⟩ := reduced_bounds δ c u y t hu2 hδ0 b1 b2
      have hρ := rho_small η c u y t hη0 hη1 hce hte hU hY
      have ha : |m1 - qC| ≤ |u| + |y| := by
        have : m1 - qC = u + y := by rw [hu, hy]; ring
        rw [this]; exact abs_add_le _ _
      have hb : |m2 - qC| ≤ |u| + |y| := by
        have : m2 - qC = u + -y := by rw [hu, hy]; ring
        rw [this, ← abs_neg y]; exact abs_add_le _ _
      have hρq : |u| + |y| ≤ qC / 2 := by linarith only [hρ, hη1, hq.1]
      have hρs : |u| + |y| ≤ sC * η / 16 := by
        have := mul_le_mul_of_nonneg_left hs.1.le hη0.le
        linarith only [hρ, this, hη0]
      obtain ⟨ha1, ha2, -⟩ := near_q_facts m1 _ hρq ha
      obtain ⟨hb1, hb2, -⟩ := near_q_facts m2 _ hρq hb
      have hlow := mi_lower (r12 p) hrl (by linarith) (by rw [hmA0]; linarith) (by linarith)
        (by rw [hmB0]; linarith)
      rw [hS, hmA0, hmB0] at hlow
      refine near_eq η (|u| + |y|) m1 m2 c I hη0 hη1 (by positivity) hρq hρs ha hb hcq ?_
      have e : m1 * (1 - m1) * m2 * (1 - m2) = m1 * (1 - m1) * (m2 * (1 - m2)) := by ring
      rw [e] at hlow; exact hlow
    · have hb1' : δ ≤ c - sC * (sC - u) + (sC - u) ^ 2 - y ^ 2 := by
        have e : c - sC * (sC - u) + (sC - u) ^ 2 - y ^ 2 = c - sC * u + u ^ 2 - y ^ 2 := by ring
        rw [e]; exact b1
      obtain ⟨hU, hY⟩ := reduced_bounds δ c (sC - u) y (-t) (by linarith) hδ0 hb1' (by linarith)
      rw [abs_neg] at hU
      have hρ := rho_small η c (sC - u) y t hη0 hη1 hce hte hU hY
      have h12 := one_sub_two_q
      have ha : |(1 - m1) - qC| ≤ |sC - u| + |y| := by
        have : (1 - m1) - qC = (sC - u) + -y := by rw [hu, hy]; linear_combination h12
        rw [this, ← abs_neg y]; exact abs_add_le _ _
      have hb : |(1 - m2) - qC| ≤ |sC - u| + |y| := by
        have : (1 - m2) - qC = (sC - u) + y := by rw [hu, hy]; linear_combination h12
        rw [this]; exact abs_add_le _ _
      have hρq : |sC - u| + |y| ≤ qC / 2 := by linarith only [hρ, hη1, hq.1]
      have hρs : |sC - u| + |y| ≤ sC * η / 16 := by
        have := mul_le_mul_of_nonneg_left hs.1.le hη0.le
        linarith only [hρ, this, hη0]
      obtain ⟨ha1, ha2, -⟩ := near_q_facts (1 - m1) _ hρq ha
      obtain ⟨hb1, hb2, -⟩ := near_q_facts (1 - m2) _ hρq hb
      have hlow := mi_lower (r12 p) hrl (by linarith) (by rw [hmA0]; linarith) (by linarith)
        (by rw [hmB0]; linarith)
      rw [hS, hmA0, hmB0] at hlow
      refine near_eq η (|sC - u| + |y|) (1 - m1) (1 - m2) c I hη0 hη1 (by positivity) hρq hρs
        ha hb hcq ?_
      have e1 : m1 * (1 - m1) * m2 * (1 - m2)
          = (1 - m1) * (1 - (1 - m1)) * ((1 - m2) * (1 - (1 - m2))) := by ring
      have e2 : 1 / (m1 * m2) ^ 2 + 1 / (m1 * (1 - m2)) ^ 2 + 1 / ((1 - m1) * m2) ^ 2
            + 1 / ((1 - m1) * (1 - m2)) ^ 2
          = 1 / ((1 - m1) * (1 - m2)) ^ 2 + 1 / ((1 - m1) * (1 - (1 - m2))) ^ 2
            + 1 / ((1 - (1 - m1)) * (1 - m2)) ^ 2
            + 1 / ((1 - (1 - m1)) * (1 - (1 - m2))) ^ 2 := by
        simp only [sub_sub_cancel]; ring
      rw [e1, e2] at hlow; exact hlow
  have hcabs : |c| ≤ (1 + η) * qC * Real.sqrt I := by
    have h0 : 0 ≤ (1 + η) * qC * Real.sqrt I := by positivity
    have : c ^ 2 ≤ ((1 + η) * qC * Real.sqrt I) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI0]; linarith
    exact abs_le_of_sq_le_sq this h0
  have hiiv := hii hδ0
  have h8 : 8 * c ^ 2 / sC ^ 2 ≤ I / sC ^ 2 := div_le_div_of_nonneg_right hpin (by positivity)
  have hsq : Real.sqrt (Ir / (2 * KC)) = qC * Real.sqrt I / Real.sqrt 2 := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_sq hq0.le, Real.sqrt_div hI0]
    ring
  rw [hsq]
  have hmain : Real.sqrt 2 * δ ≤ (1 + η) * qC * Real.sqrt I + sC * |t| + (I / sC ^ 2 + 2 * t ^ 2) := by
    linarith
  have hrest : (I / sC ^ 2 + 2 * t ^ 2) / Real.sqrt 2 ≤ C * (Ir + t ^ 2) := by
    have h1 : (I / sC ^ 2 + 2 * t ^ 2) / Real.sqrt 2 ≤ I / sC ^ 2 + 2 * t ^ 2 := by
      have hge : 1 ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      exact div_le_self (by positivity) hge
    have h2 : I / sC ^ 2 ≤ 1 / sC ^ 2 * Ir := by
      rw [div_le_iff₀ (by positivity)]; field_simp; linarith
    have h3 : 1 / sC ^ 2 * Ir + 2 * t ^ 2 ≤ C * (Ir + t ^ 2) := by
      rw [hC]
      have a1 : 0 ≤ sC / (2 * ε) * (Ir + t ^ 2) := by positivity
      have a2 : 0 ≤ 1 / sC ^ 2 * t ^ 2 := by positivity
      have a3 : 0 ≤ 2 * Ir := by positivity
      linarith only [a1, a2, a3]
    linarith
  have hδle : δ ≤ ((1 + η) * qC * Real.sqrt I + sC * |t| + (I / sC ^ 2 + 2 * t ^ 2)) / Real.sqrt 2 := by
    rw [le_div_iff₀ hsqrt2]; linarith
  have e : ((1 + η) * qC * Real.sqrt I + sC * |t| + (I / sC ^ 2 + 2 * t ^ 2)) / Real.sqrt 2
      = (1 + η) * (qC * Real.sqrt I / Real.sqrt 2) + sC * |t| / Real.sqrt 2
        + (I / sC ^ 2 + 2 * t ^ 2) / Real.sqrt 2 := by ring
  rw [e] at hδle
  linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

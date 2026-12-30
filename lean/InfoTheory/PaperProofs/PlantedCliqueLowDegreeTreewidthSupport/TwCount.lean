import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.CitedInputs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Lemma (labelled bounded-treewidth graph count): `N(v,w) ≤ v! [4 (w+1) 2^w]^v`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Real

theorem tw_zero_eq_bot {v : ℕ} {G : SimpleGraph (Fin v)} (h : HasTreewidthAtMost G 0) : G = ⊥ := by
  obtain ⟨ι, _, T, bag, -, -, hedge, -, hcard⟩ := h
  ext x y
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hxy
  obtain ⟨i, hx, hy⟩ := hedge x y hxy
  have := Finset.one_lt_card.2 ⟨x, hx, y, hy, G.ne_of_adj hxy⟩
  have := hcard i
  omega

theorem labelledTwCount_le_pow (v w : ℕ) : labelledTwCount v w ≤ 2 ^ (v * v) := by
  classical
  haveI := simpleGraph_finite v
  have h1 : labelledTwCount v w ≤ Nat.card (SimpleGraph (Fin v)) := Finite.card_subtype_le _
  have hinj : Function.Injective (fun (G : SimpleGraph (Fin v)) (x y : Fin v) => decide (G.Adj x y)) := by
    intro G H h
    ext x y
    simpa using congrFun (congrFun h x) y
  have h2 := Nat.card_le_card_of_injective _ hinj
  have h3 : Nat.card (Fin v → Fin v → Bool) = 2 ^ (v * v) := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_fun, ← pow_mul]
  omega

theorem labelledTwCount_zero (v : ℕ) : labelledTwCount v 0 ≤ 1 := by
  haveI := simpleGraph_finite v
  apply Finite.card_le_one_iff_subsingleton.2
  constructor
  rintro ⟨G, hG⟩ ⟨H, hH⟩
  exact Subtype.ext ((tw_zero_eq_bot hG).trans (tw_zero_eq_bot hH).symm)

/-- **Lemma (labelled bounded-treewidth graph count).** Using the Baste–Noy–Sau bound for
`1 ≤ w ≤ v` and direct counting otherwise, `N(v,w) ≤ v! [4(w+1) 2^w]^v` for all `v, w`. -/
theorem tw_count (hB : BasteNoySauBound) (v w : ℕ) :
    (labelledTwCount v w : ℝ) ≤ v.factorial * (4 * (w + 1) * 2 ^ w) ^ v := by
  have hfac : (1:ℝ) ≤ v.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero v)
  have hbase : (1:ℝ) ≤ 4 * (w + 1) * 2 ^ w := by
    have : (1:ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
    nlinarith [(w.cast_nonneg : (0:ℝ) ≤ w)]
  have hR1 : (1:ℝ) ≤ v.factorial * (4 * (w + 1) * 2 ^ w) ^ v :=
    one_le_mul_of_one_le_of_one_le hfac (one_le_pow₀ hbase)
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have := labelledTwCount_zero v
    have : (labelledTwCount v 0 : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  rcases lt_or_ge v w with hvw | hvw
  · have h := labelledTwCount_le_pow v w
    have h' : (labelledTwCount v w : ℝ) ≤ (2:ℝ) ^ (v * v) := by exact_mod_cast h
    have hpow : (2:ℝ) ^ (v * v) ≤ ((2:ℝ) ^ w) ^ v := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hw2 : (2:ℝ) ^ w ≤ 4 * (w + 1) * 2 ^ w := by
      have : (0:ℝ) < 2 ^ w := by positivity
      nlinarith [(w.cast_nonneg : (0:ℝ) ≤ w)]
    calc (labelledTwCount v w : ℝ) ≤ ((2:ℝ) ^ w) ^ v := h'.trans hpow
      _ ≤ (4 * (w + 1) * 2 ^ w) ^ v := pow_le_pow_left₀ (by positivity) hw2 v
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hfac
  · have h := hB v w hw hvw
    have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw
    have hden : (1:ℝ) ≤ (2:ℝ) ^ (w * (w + 1) / 2) * (w:ℝ) ^ w :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hw1)
    have hnum : 0 ≤ ((w:ℝ) * 2 ^ w * v) ^ v := by positivity
    have h1 : (labelledTwCount v w : ℝ) ≤ ((w:ℝ) * 2 ^ w * v) ^ v :=
      h.trans (div_le_self hnum hden)
    have hst : (v:ℝ) ^ v ≤ v.factorial * exp 1 ^ v := by
      have := Real.pow_div_factorial_le_exp (v:ℝ) (by positivity) v
      rw [div_le_iff₀ (by positivity)] at this
      rw [← Real.exp_nat_mul, mul_one]
      linarith
    have he : exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
    have hstep : (w:ℝ) * 2 ^ w * exp 1 ≤ 4 * (w + 1) * 2 ^ w := by
      have : (0:ℝ) < 2 ^ w := by positivity
      nlinarith [(w.cast_nonneg : (0:ℝ) ≤ w), Real.exp_pos 1]
    calc (labelledTwCount v w : ℝ) ≤ ((w:ℝ) * 2 ^ w) ^ v * (v:ℝ) ^ v := by rw [← mul_pow]; exact h1
      _ ≤ ((w:ℝ) * 2 ^ w) ^ v * (v.factorial * exp 1 ^ v) :=
          mul_le_mul_of_nonneg_left hst (by positivity)
      _ = v.factorial * ((w:ℝ) * 2 ^ w * exp 1) ^ v := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep v) (by positivity)

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

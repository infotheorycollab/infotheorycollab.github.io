import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Lemma1cd

/-!
# Lemma 1(b) for a general reference law and the lower bounds of Lemma 1(d)

* `pinsker_signs` (Lemma 1(b)): for laws `P, P'` on `{±1}` with `P ≪ P'` and sign means
  `μ, μ'`, `(μ - μ')² ≤ 2 D(P ‖ P')` (nats).  (If `P` is not absolutely continuous with respect
  to `P'`, the divergence is `+∞` and the claim is empty.)
* `mi_pinsker` (Lemma 1(d), first claim): for every law of two bits with covariance `c`,
  `8 c² ≤ ln 2 · I(Y₁;Y₂)` (the left side of the Lean statement is `MI`, in nats).
* `mi_lower` (Lemma 1(d), lower bound): with marginals in `(0,1)`,
  `c²/(2V) - |c|³/6 · Σ Π(y₁,y₂)⁻² ≤ ln 2 · I(Y₁;Y₂)`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset InfoTheory InfoTheory.Bridge

/-- **Lemma 1(b)** (Pinsker for signs, general reference law), in nats.  Signs: `false ↦ +1`,
`true ↦ -1`, so the sign mean of `P` is `P false - P true`. -/
theorem pinsker_signs (P P' : Bool → ℝ) (hP : IsLaw P) (hP' : IsLaw P')
    (hac : ∀ b, P' b = 0 → P b = 0) :
    ((P false - P true) - (P' false - P' true)) ^ 2 ≤ 2 * klN P P' := by
  have hp := pinsker_bool (toPD P hP) (toPD P' hP') (fun a h => hac a h)
  have e := klN_eq_klDivergence (toPD P hP) (toPD P' hP')
  simp only [toPD] at e hp
  rw [e]
  have h1 := hP.2; have h2 := hP'.2
  simp only [Fintype.sum_bool] at h1 h2
  have : (P false - P true) - (P' false - P' true) = -2 * (P true - P' true) := by linarith
  rw [this]
  nlinarith

/-- **Lemma 1(d), first claim** (Pinsker form), in nats: `8 c² ≤ I(Y₁;Y₂)`. -/
theorem mi_pinsker (r : Bool × Bool → ℝ) (hr : IsLaw r) :
    8 * (r (true, true) - mA r true * mB r true) ^ 2 ≤ MI r := by
  set c := r (true, true) - mA r true * mB r true with hc
  set Pi : Bool × Bool → ℝ := fun x => mA r x.1 * mB r x.2 with hPi
  have hsum := hr.2
  rw [sum_bb] at hsum
  have eA : ∀ a, mA r a = r (a, true) + r (a, false) := fun a => by
    simp [mA]
  have eB : ∀ b, mB r b = r (true, b) + r (false, b) := fun b => by
    simp [mB]
  have hff : r (false, false) = 1 - r (true, true) - r (true, false) - r (false, true) := by
    linarith
  have hdiff2 : ∀ x, (r x - Pi x) ^ 2 = c ^ 2 := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp only [hPi, hc, eA, eB, hff] <;> ring
  have hdiff : ∀ x, |r x - Pi x| = |c| := fun x => by
    rw [← Real.sqrt_sq_eq_abs, hdiff2 x, Real.sqrt_sq_eq_abs]
  have hPi0 : ∀ x, 0 ≤ Pi x := fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => hr.1 _) (Finset.sum_nonneg fun _ _ => hr.1 _)
  have hPi1 : ∑ x, Pi x = 1 := by
    simp only [hPi]
    rw [sum_bb, eA, eA, eB, eB]
    have : (r (true, true) + r (true, false)) * (r (true, true) + r (false, true))
        + (r (true, true) + r (true, false)) * (r (true, false) + r (false, false))
        + (r (false, true) + r (false, false)) * (r (true, true) + r (false, true))
        + (r (false, true) + r (false, false)) * (r (true, false) + r (false, false))
        = (r (true, true) + r (true, false) + r (false, true) + r (false, false)) ^ 2 := by ring
    rw [this, hsum]; norm_num
  have hac : ∀ x, Pi x = 0 → r x = 0 := by
    intro x hx
    rcases mul_eq_zero.mp hx with h | h
    · exact le_antisymm (h ▸ mA_ge r hr.1 x) (hr.1 x)
    · exact le_antisymm (h ▸ mB_ge r hr.1 x) (hr.1 x)
  let PiD : ProbDist (Bool × Bool) := ⟨Pi, hPi0, hPi1⟩
  have hp := pinsker_inequality (toPD r hr) PiD (fun a h => hac a h)
  have e := klN_eq_klDivergence (toPD r hr) PiD
  simp only [toPD, PiD] at e hp
  unfold tvDistance at hp
  simp only at hp
  rw [Finset.sum_congr rfl fun x _ => hdiff x, Finset.sum_const, Finset.card_univ] at hp
  have hcard : Fintype.card (Bool × Bool) = 4 := rfl
  rw [hcard] at hp
  rw [MI_eq_klN r hr.1, e]
  have hsq := sq_abs c
  norm_num at hp
  nlinarith

/-- **Lemma 1(d), lower bound**, in nats: with marginals in `(0,1)`,
`c²/(2V) - |c|³/6 · Σ Π⁻² ≤ I(Y₁;Y₂)`. -/
theorem mi_lower (r : Bool × Bool → ℝ) (hr : IsLaw r)
    (hm1 : 0 < mA r true) (hm1' : 0 < mA r false) (hm2 : 0 < mB r true) (hm2' : 0 < mB r false) :
    (r (true, true) - mA r true * mB r true) ^ 2 /
        (2 * (mA r true * mA r false * mB r true * mB r false))
      - |r (true, true) - mA r true * mB r true| ^ 3 / 6 *
        ∑ x : Bool × Bool, 1 / (mA r x.1 * mB r x.2) ^ 2 ≤ MI r := by
  set c := r (true, true) - mA r true * mB r true with hc
  set Pi : Bool × Bool → ℝ := fun x => mA r x.1 * mB r x.2 with hPi
  have hPpos : ∀ x, 0 < Pi x := by
    rintro ⟨a, b⟩; cases a <;> cases b <;> simp only [hPi] <;> positivity
  have hsum := hr.2
  rw [sum_bb] at hsum
  have eA : ∀ a, mA r a = r (a, true) + r (a, false) := fun a => by
    simp [mA]
  have eB : ∀ b, mB r b = r (true, b) + r (false, b) := fun b => by
    simp [mB]
  have s1 : mA r true + mA r false = 1 := by rw [eA, eA]; linarith
  have s2 : mB r true + mB r false = 1 := by rw [eB, eB]; linarith
  have hff : r (false, false) = 1 - r (true, true) - r (true, false) - r (false, true) := by
    linarith
  have hdiff : ∀ x, (r x - Pi x) ^ 2 = c ^ 2 := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp only [hPi, hc, eA, eB, hff] <;> ring
  have habs : ∀ x, |r x - Pi x| = |c| := fun x => by
    rw [← Real.sqrt_sq_eq_abs, hdiff x, Real.sqrt_sq_eq_abs]
  -- termwise: `r log(r/Π) = Π φ((r-Π)/Π) + (r - Π)`
  have hterm : ∀ x, r x * Real.log (r x / Pi x) = Pi x * phi ((r x - Pi x) / Pi x) + (r x - Pi x) := by
    intro x
    have hne := (hPpos x).ne'
    have e1 : 1 + (r x - Pi x) / Pi x = r x / Pi x := by field_simp; ring
    unfold phi; rw [e1]; field_simp; ring
  have hMI : MI r = ∑ x, Pi x * phi ((r x - Pi x) / Pi x) := by
    rw [MI_eq_klN r hr.1]
    unfold klN
    simp only [← hPi]
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib]
    have : ∑ x, (r x - Pi x) = 0 := by
      rw [Finset.sum_sub_distrib, hr.2]
      simp only [hPi]
      rw [sum_bb]
      have : mA r true * mB r true + mA r true * mB r false + mA r false * mB r true
          + mA r false * mB r false = (mA r true + mA r false) * (mB r true + mB r false) := by ring
      rw [this, s1, s2]; ring
    rw [this, add_zero]
  have hlow : ∀ x, c ^ 2 / 2 * (1 / Pi x) - |c| ^ 3 / 6 * (1 / Pi x ^ 2)
      ≤ Pi x * phi ((r x - Pi x) / Pi x) := by
    intro x
    have hne := (hPpos x).ne'
    have ht : -1 ≤ (r x - Pi x) / Pi x := by
      rw [le_div_iff₀ (hPpos x)]; linarith [hr.1 x]
    have h1 := mul_le_mul_of_nonneg_left (phi_lower _ ht) (hPpos x).le
    have e2 : ((r x - Pi x) / Pi x) ^ 2 = c ^ 2 / Pi x ^ 2 := by rw [div_pow, hdiff]
    have e3 : |(r x - Pi x) / Pi x| ^ 3 = |c| ^ 3 / Pi x ^ 3 := by
      rw [abs_div, abs_of_pos (hPpos x), div_pow, habs]
    rw [e2, e3] at h1
    have e4 : Pi x * (c ^ 2 / Pi x ^ 2 / 2 - |c| ^ 3 / Pi x ^ 3 / 6)
        = c ^ 2 / 2 * (1 / Pi x) - |c| ^ 3 / 6 * (1 / Pi x ^ 2) := by
      field_simp
    linarith
  have hS := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hlow x
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hS
  have hinv : ∑ x, 1 / Pi x = 1 / (mA r true * mA r false * mB r true * mB r false) := by
    rw [sum_bb]; simp only [hPi]
    field_simp
    linear_combination (mB r true + mB r false) * s1 + s2
  rw [hinv] at hS
  rw [hMI]
  have e5 : c ^ 2 / (2 * (mA r true * mA r false * mB r true * mB r false))
      = c ^ 2 / 2 * (1 / (mA r true * mA r false * mB r true * mB r false)) := by
    field_simp
  rw [e5]
  exact hS

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

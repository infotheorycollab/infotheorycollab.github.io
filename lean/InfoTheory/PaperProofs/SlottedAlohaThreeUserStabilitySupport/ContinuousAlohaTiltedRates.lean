import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaKernel
import Lean.Util.CollectAxioms

/-! Generator conditions for applying the countable Harris theorem after
Anantharam's one-coordinate stationary silence tilt. -/

open Finset unitInterval
open scoped BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem silence_bounds {m : ℕ} (p : Fin m → I) (q : AlohaCTState m) (j : Fin m) :
    1 - (p j : ℝ) ≤ ordinaryAlohaSilence p q j ∧
      0 ≤ ordinaryAlohaSilence p q j ∧ ordinaryAlohaSilence p q j ≤ 1 := by
  have h₀ : 0 ≤ (p j : ℝ) := (p j).2.1
  have h₁ : (p j : ℝ) ≤ 1 := (p j).2.2
  unfold ordinaryAlohaSilence
  split_ifs
  · exact ⟨sub_le_self _ h₀, zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, sub_nonneg.mpr h₁, sub_le_self _ h₀⟩

private theorem silence_antitone {m : ℕ} (p : Fin m → I) (j : Fin m) :
    Antitone (fun q : AlohaCTState m => ordinaryAlohaSilence p q j) := by
  intro q r h
  by_cases hq : q j = 0
  · simpa only [ordinaryAlohaSilence, ite_eq_left hq] using (silence_bounds p r j).2.2
  · have hr : r j ≠ 0 := fun hz => hq (Nat.eq_zero_of_le_zero (hz ▸ h j))
    simp [ordinaryAlohaSilence, hq, hr]

private theorem silence_prod_antitone {m : ℕ} (p : Fin m → I) (S : Finset (Fin m)) :
    Antitone (fun q : AlohaCTState m => ∏ j ∈ S, ordinaryAlohaSilence p q j) := by
  intro q r h
  exact Finset.prod_le_prod₀ (fun j _ => (silence_bounds p r j).2.1)
    (fun j _ => silence_antitone p j h)

private theorem silence_prod_bounds {m : ℕ} (p : Fin m → I) (q : AlohaCTState m)
    (S : Finset (Fin m)) : (∏ j ∈ S, ordinaryAlohaSilence p q j) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg (fun j _ => (silence_bounds p q j).2.1), ?_⟩
  calc
    _ ≤ ∏ _j ∈ S, (1 : ℝ) := Finset.prod_le_prod₀
      (fun j _ => (silence_bounds p q j).2.1) (fun j _ => (silence_bounds p q j).2.2)
    _ = 1 := Finset.prod_const_one

/-- The birth rates after division by one user's silence weight. -/
def alohaCTTiltedBirth {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I) (j i : Fin m)
    (q : AlohaCTState m) : ℝ :=
  (rates i : ℝ) / ordinaryAlohaSilence p q j

/-- The death rates after division by one user's silence weight. -/
def alohaCTTiltedDeath {m : ℕ} (p₁ : I) (p : Fin m → I) (j i : Fin m)
    (q : AlohaCTState m) : ℝ :=
  ((1 - (p₁ : ℝ)) * ((1 - ordinaryAlohaSilence p q i) *
    ∏ k ∈ univ.erase i, ordinaryAlohaSilence p q k)) / ordinaryAlohaSilence p q j

/-- After the time change, birth rates are increasing in the state, with a
uniform upper bound whenever the tilted user has access probability below one. -/
theorem aloha_ct_tilted_birth_monotone {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (j i : Fin m) (hp : (p j : ℝ) < 1) :
    Monotone (alohaCTTiltedBirth rates p j i) ∧
      ∀ q, alohaCTTiltedBirth rates p j i q ≤ (rates i : ℝ) / (1 - (p j : ℝ)) := by
  have hj : 0 < 1 - (p j : ℝ) := sub_pos.mpr hp
  refine ⟨fun q r h => ?_, fun q => ?_⟩
  · exact div_le_div_of_nonneg_left (rates i).2 (hj.trans_le (silence_bounds p r j).1)
      (silence_antitone p j h)
  · exact div_le_div_of_nonneg_left (rates i).2 hj (silence_bounds p q j).1

/-- A death rate decreases in the other queues at a fixed local queue length.
If another user's silence factor occurs in the numerator, the tilt cancels
it. If the same user is tilted, its local factor is fixed. -/
theorem aloha_ct_tilted_death_antitone {m : ℕ} (p₁ : I) (p : Fin m → I) (j i : Fin m)
    (hp : (p j : ℝ) < 1) {q r : AlohaCTState m} (hqr : q ≤ r) (hi : q i = r i) :
    alohaCTTiltedDeath p₁ p j i r ≤ alohaCTTiltedDeath p₁ p j i q := by
  have hs (x : AlohaCTState m) : 0 < ordinaryAlohaSilence p x j :=
    (sub_pos.mpr hp).trans_le (silence_bounds p x j).1
  have heq : ordinaryAlohaSilence p q i = ordinaryAlohaSilence p r i := by
    simp only [ordinaryAlohaSilence, hi]
  have ha : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.2.2
  have hb : 0 ≤ 1 - ordinaryAlohaSilence p q i := sub_nonneg.mpr (silence_bounds p q i).2.2
  by_cases hij : j = i
  · subst j
    unfold alohaCTTiltedDeath
    rw [← heq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (silence_prod_antitone p (univ.erase i) hqr) hb) ha)
      (hs q).le
  · have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij, mem_univ _⟩
    have cancel (x : AlohaCTState m) :
        alohaCTTiltedDeath p₁ p j i x =
          (1 - (p₁ : ℝ)) * ((1 - ordinaryAlohaSilence p x i) *
            ∏ k ∈ (univ.erase i).erase j, ordinaryAlohaSilence p x k) := by
      unfold alohaCTTiltedDeath
      rw [← Finset.mul_prod_erase _ (ordinaryAlohaSilence p x) hj]
      field_simp [(hs x).ne']
    rw [cancel r, cancel q, ← heq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (silence_prod_antitone p ((univ.erase i).erase j) hqr) hb) ha

/-- The rescaled departure rates are uniformly bounded over the countable
queue state space. -/
theorem aloha_ct_tilted_death_bound {m : ℕ} (p₁ : I) (p : Fin m → I) (j i : Fin m)
    (hp : (p j : ℝ) < 1) (q : AlohaCTState m) :
    alohaCTTiltedDeath p₁ p j i q ≤ 1 / (1 - (p j : ℝ)) := by
  have ha : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.2.2
  have hb : 0 ≤ 1 - ordinaryAlohaSilence p q i := sub_nonneg.mpr (silence_bounds p q i).2.2
  have hf := silence_prod_bounds p q (univ.erase i)
  have hj : 0 < 1 - (p j : ℝ) := sub_pos.mpr hp
  calc
    alohaCTTiltedDeath p₁ p j i q ≤ 1 / ordinaryAlohaSilence p q j := by
      apply div_le_div_of_nonneg_right _ (silence_bounds p q j).2.1
      calc
        _ ≤ 1 * (1 * (1 : ℝ)) :=
          mul_le_mul ((sub_le_self _ p₁.2.1))
            (mul_le_mul (sub_le_self _ (silence_bounds p q i).2.1) hf.2 hf.1 zero_le_one)
            (mul_nonneg hb hf.1) zero_le_one
        _ = 1 := by simp
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hj (silence_bounds p q j).1

/-- The normalized silence tilt cancels with the time-change division in
every stationary flux term. -/
theorem aloha_ct_tilted_stationary_flux {w g Z rate : ℝ} (hg : 0 < g) :
    (w * g / Z) * (rate / g) = w * rate / Z := by
  field_simp [hg.ne']

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_tilted_birth_monotone, ``aloha_ct_tilted_death_antitone,
      ``aloha_ct_tilted_death_bound, ``aloha_ct_tilted_stationary_flux] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

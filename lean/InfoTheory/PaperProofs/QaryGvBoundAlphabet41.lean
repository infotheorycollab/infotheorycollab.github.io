import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Simplex
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Pole
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Laplace
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.TierEquality
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.MarginBounds
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.TierCertificates
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Expurgation
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.TypeCounting
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.JetExpurgation
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.LaplaceCurvature
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.OrderTwoAlphabet
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorRate
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.ZetaFromRoots
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.FormalDivisorSeries
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.GeneralJetShell
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.PoleProfile
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.OrderTwoRateCertificates
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.OrderTwoTower

/-! Finite entropy and prefix-agreement identities for Taylor-jet alphabet restriction. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The auxiliary pair law on the two retained letters, before drawing their jets. -/
noncomputable def letterPairWeight (q : ℕ) (δ : ℝ) (a b : Fin q) : ℝ :=
  if a = b then (1 - δ) / q else δ / ((q : ℝ) * ((q : ℝ) - 1))

/-- Total probability that the two conditionally independent draws belong to one cell. -/
noncomputable def pairAgreement {q : ℕ} (δ : ℝ) (p : Fin q → ℝ) : ℝ :=
  ∑ a, ∑ b, letterPairWeight q δ a b * (p a * p b)

private theorem pairAgreement_eq {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) (p : Fin q → ℝ) :
    pairAgreement δ p =
      (δ * q / ((q : ℝ) - 1)) * ((∑ a, p a) / q)^2 +
        ((1 - δ * q / ((q : ℝ) - 1)) / q) * ∑ a, p a ^ 2 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hweight (a b : Fin q) :
      letterPairWeight q δ a b =
        δ / ((q : ℝ) * ((q : ℝ) - 1)) +
          if a = b then (1 - δ) / q - δ / ((q : ℝ) * ((q : ℝ) - 1)) else 0 := by
    unfold letterPairWeight
    split_ifs <;> ring
  unfold pairAgreement
  simp_rw [hweight, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag (a : Fin q) :
      (∑ b, (if a = b then (1 - δ) / (q : ℝ) - δ / ((q : ℝ) * ((q : ℝ) - 1))
        else 0) * (p a * p b)) =
          ((1 - δ) / (q : ℝ) - δ / ((q : ℝ) * ((q : ℝ) - 1))) * p a ^ 2 := by
    simp_rw [ite_mul, zero_mul]
    simp [pow_two]
  simp_rw [hdiag, ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp [show (q : ℝ) ≠ 0 by positivity, (sub_pos.mpr hq').ne']
  ring

/-- The leaf mass of a letter on a given prefix. -/
noncomputable def prefixMass {K : Type*} [Fintype K] [DecidableEq K] {q r : ℕ}
    (p : Fin q → ProbDist (Fin r → K)) (j : Fin (r - 1)) (a : Fin q)
    (u : Fin (j.val + 1) → K) : ℝ :=
  ∑ x, if (fun i : Fin (j.val + 1) => x ⟨i.val, by omega⟩) = u then (p a).pmf x else 0

/-- Natural-log Shannon entropy, using the zero-mass convention of the paper. -/
noncomputable def jetEntropy {K : Type*} [Fintype K] (p : ProbDist K) : ℝ :=
  ∑ x, (p.pmf x) * Real.log (1 / p.pmf x)

/-- Proposition 2. The lower-level match probabilities expand by the letter-pair law.
At the last level, disjoint leaf supports remove all off-diagonal letter pairs. -/
theorem treeLevelThreshold {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q r ℓ : ℕ}
    (hq : 3 ≤ q) (_hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) (hQ : Fintype.card K = ℓ ^ 2)
    (δ : ℝ) (_hδ : 0 < δ) (_hδ' : δ < 1 - 1 / (q : ℝ))
    (p : Fin q → ProbDist (Fin r → K))
    (disjoint : ∀ a b, a ≠ b → ∀ x, (p a).pmf x * (p b).pmf x = 0) :
    let Q : ℝ := Fintype.card K
    let L := Real.log Q
    let γ : ℝ := 1 / ((ℓ : ℝ) - 1)
    let H_GV := δ * Real.log (((q : ℝ) - 1) / δ) + (1 - δ) * Real.log (1 / (1 - δ))
    let H := (∑ a, jetEntropy (p a)) / q
    let a₀ := r + γ - (H_GV + H) / L
    let α := δ * q / ((q : ℝ) - 1)
    let C := L * (Q / (Q - 1)) * (1 - δ)
    let E := (∑ j : Fin (r - 1), ∑ u, pairAgreement δ (fun a => prefixMass p j a u)) +
      (Q / (Q - 1)) * ∑ x, pairAgreement δ (fun a => (p a).pmf x)
    L * (E - a₀) = H_GV - (r + γ) * L + H +
      L * (∑ j : Fin (r - 1), ∑ u,
        (α * ((∑ a, prefixMass p j a u) / q)^2 +
          ((1 - α) / q) * ∑ a, (prefixMass p j a u)^2)) +
      (C / q) * ∑ a, ∑ x, ((p a).pmf x)^2 := by
  dsimp only
  have hleaf (x : Fin r → K) :
      pairAgreement δ (fun a => (p a).pmf x) =
        ((1 - δ) / q) * ∑ a, ((p a).pmf x)^2 := by
    unfold pairAgreement
    have h (a b : Fin q) :
        letterPairWeight q δ a b * ((p a).pmf x * (p b).pmf x) =
          if a = b then ((1 - δ) / q) * ((p a).pmf x)^2 else 0 := by
      by_cases hab : a = b
      · subst b
        simp [letterPairWeight, pow_two]
      · simp [hab, disjoint a b hab]
    simp only [h, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  simp_rw [hleaf, pairAgreement_eq (by omega : 2 ≤ q), ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x a => ((p a).pmf x)^2)]
  have hQ₁ : 1 < Fintype.card K := by rw [hQ]; nlinarith
  have hL := (Real.log_pos (by exact_mod_cast hQ₁ : 1 < (Fintype.card K : ℝ))).ne'
  field_simp
  ring

private theorem entropyLogSum {ι : Type*} (s : Finset ι) (t m : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hzero : ∀ i ∈ s, m i = 0 → t i = 0) :
    ∑ i ∈ s, t i * Real.log (m i / t i) ≤
      (∑ i ∈ s, t i) * Real.log ((∑ i ∈ s, m i) / (∑ i ∈ s, t i)) := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h := InfoTheory.Bridge.log_sum_inequality s t m ht hm hzero
  have hterm (i : ι) (hi : i ∈ s) :
      (if t i ≤ 0 then 0 else t i * log2 (t i / m i)) =
        -(t i * Real.log (m i / t i)) / Real.log 2 := by
    by_cases hz : t i = 0
    · simp [hz]
    · have hp : 0 < t i := lt_of_le_of_ne (ht i hi) (Ne.symm hz)
      rw [if_neg hp.not_ge, log2,
        show t i / m i = (m i / t i)⁻¹ by rw [inv_div],
        Real.log_inv, ← mul_div_assoc, mul_neg]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib,
    log2, ← mul_div_assoc, div_le_div_iff_of_pos_right hlog] at h
  have he :
      Real.log ((∑ i ∈ s, t i) / (∑ i ∈ s, m i)) =
        -Real.log ((∑ i ∈ s, m i) / (∑ i ∈ s, t i)) := by
    rw [← Real.log_inv, inv_div]
  rw [he, mul_neg] at h
  exact neg_le_neg_iff.mp h

/-- The two inequalities in Proposition 3, including zero-probability tiers. -/
theorem tierEntropyBound {ι X : Type*} [Fintype ι] (tier : ι → Finset X)
    (p : ι → X → ℝ) (hp : ∀ a, ∀ x ∈ tier a, 0 ≤ p a x)
    (M : ℕ) (hM : (∑ a, (tier a).card) ≤ M) :
    let t := fun a => ∑ x ∈ tier a, p a x
    let T := ∑ a, t a
    let bound := ∑ a, t a * Real.log ((tier a).card / t a)
    (∑ a, ∑ x ∈ tier a, p a x * Real.log (1 / p a x)) ≤ bound ∧
      bound ≤ T * Real.log (M / T) := by
  dsimp only
  let t (a : ι) := ∑ x ∈ tier a, p a x
  have ht (a : ι) : 0 ≤ t a := Finset.sum_nonneg (hp a)
  constructor
  · apply Finset.sum_le_sum
    intro a _
    simpa using entropyLogSum (tier a) (p a) (fun _ => 1) (hp a)
      (fun _ _ => zero_le_one) (fun _ _ h => (one_ne_zero h).elim)
  · have hz (a : ι) (h : ((tier a).card : ℝ) = 0) : t a = 0 := by
      have hn : (tier a).card = 0 := by exact_mod_cast h
      simp [t, Finset.card_eq_zero.mp hn]
    refine (entropyLogSum Finset.univ t (fun a => (tier a).card)
      (fun a _ => ht a) (fun _ _ => by positivity) (fun a _ => hz a)).trans ?_
    let T := ∑ a, t a
    change T * Real.log ((∑ a, ((tier a).card : ℝ)) / T) ≤ T * Real.log (M / T)
    by_cases hT : T = 0
    · simp [hT]
    · have hTp : 0 < T := lt_of_le_of_ne (Finset.sum_nonneg (fun a _ => ht a)) (Ne.symm hT)
      have hMass : 0 < ∑ a, ((tier a).card : ℝ) := by
        by_contra! h
        have hsum := le_antisymm h (Finset.sum_nonneg (fun a _ => Nat.cast_nonneg (tier a).card))
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun a (_ : a ∈ Finset.univ) => Nat.cast_nonneg (α := ℝ) (tier a).card)).mp hsum
        exact hT (Finset.sum_eq_zero fun a ha => hz a (hall a ha))
      apply mul_le_mul_of_nonneg_left _ hTp.le
      apply Real.log_le_log (div_pos hMass hTp)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hM) hTp.le

/-- The log-sum inequalities and their joint equality case in Proposition 3. -/
theorem tierEntropyLogSum {ι X : Type*} [Fintype ι] (tier : ι → Finset X)
    (p : ι → X → ℝ) (hp : ∀ a, ∀ x ∈ tier a, 0 ≤ p a x)
    (M : ℕ) (hM : (∑ a, (tier a).card) ≤ M) :
    let t (a : ι) := ∑ x ∈ tier a, p a x
    let T := ∑ a, t a
    let E := ∑ a, ∑ x ∈ tier a, p a x * Real.log (1 / p a x)
    let B := ∑ a, t a * Real.log ((tier a).card / t a)
    let C := T * Real.log (M / T)
    E ≤ B ∧ B ≤ C ∧
      (0 < T → ((E = B ∧ B = C) ↔
        (∑ a, (tier a).card) = M ∧ ∀ a x, x ∈ tier a → p a x = T / M)) ∧
      (T = 0 → E = 0 ∧ B = 0 ∧ C = 0) := by
  dsimp only
  have ⟨hE, hB⟩ := tierEntropyBound tier p hp M hM
  refine ⟨hE, hB, ?_, tierEntropy_zero tier p hp M⟩
  intro hT
  have he := tierEntropy_eq_ceiling_iff tier p hp M hM hT
  constructor
  · rintro ⟨h₁, h₂⟩
    exact he.mp (h₁.trans h₂)
  · intro h
    have hEC := he.mpr h
    exact ⟨le_antisymm hE (hB.trans hEC.symm.le), le_antisymm hB (hEC.symm.le.trans hE)⟩

/-- With three singleton buckets at a tier of size 2352, all three densities are
one and all bucket laws are uniform. The final entropy inequality is strict. -/
theorem unallocatedTierLeaves_counterexample :
    (∑ _a : Fin 3, (1 : ℝ) * Real.log (1 / 1)) <
      (∑ _a : Fin 3, (1 : ℝ)) * Real.log (2352 / (∑ _a : Fin 3, (1 : ℝ))) := by
  norm_num [Fin.sum_univ_three]
  positivity

/-- First-digit marginal in the one-bucket order-two prescription. -/
noncomputable def orderTwoPrefix {q : ℕ} (mega : Fin q) (t : ℝ) (j : Fin 49) (a : Fin q) : ℝ :=
  if j = 0 then (if a = mega then 1 - t else 1) else if a = mega then t / 48 else 0

/-- The first-prefix agreement mass in Lemma 2, computed from the letter-pair law. -/
theorem orderTwoFirstMatch {q : ℕ} (hq : 2 ≤ q) (mega : Fin q) (t δ : ℝ) :
    ∑ j : Fin 49, pairAgreement δ (orderTwoPrefix mega t j) =
      1 - 2 * t / q + (1 - δ) * 49 * t ^ 2 / (48 * q) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hz (a : Fin q) : orderTwoPrefix mega t 0 a = 1 - if a = mega then t else 0 := by
    by_cases h : a = mega <;> simp [orderTwoPrefix, h]
  have hsq (a : Fin q) : orderTwoPrefix mega t 0 a ^ 2 =
      1 + if a = mega then t ^ 2 - 2 * t else 0 := by
    by_cases h : a = mega <;> simp [orderTwoPrefix, h] <;> ring
  have hzero : ∑ a, orderTwoPrefix mega t 0 a = q - t := by
    simp [hz, Finset.sum_sub_distrib]
  have hsqzero : ∑ a, orderTwoPrefix mega t 0 a ^ 2 = q + t ^ 2 - 2 * t := by
    simp [hsq, Finset.sum_add_distrib]
    ring
  have hnon (j : Fin 49) (hj : j ≠ 0) :
      (∑ a, orderTwoPrefix mega t j a) = t / 48 ∧
        (∑ a, orderTwoPrefix mega t j a ^ 2) = (t / 48) ^ 2 := by
    constructor
    · simp [orderTwoPrefix, hj]
    · simp_rw [orderTwoPrefix, if_neg hj, ite_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      simp
  rw [Fin.sum_univ_succ, pairAgreement_eq hq, hzero, hsqzero]
  have hterm (j : Fin 48) : pairAgreement δ (orderTwoPrefix mega t j.succ) =
        (δ * q / ((q : ℝ) - 1)) * ((t / 48) / q)^2 +
          ((1 - δ * q / ((q : ℝ) - 1)) / q) * (t / 48)^2 := by
    rw [pairAgreement_eq hq, (hnon j.succ j.succ_ne_zero).1, (hnon j.succ j.succ_ne_zero).2]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp
  <;> ring

/-- The complete-jet agreement mass from disjoint letter supports and the
single-bucket collision norm. -/
theorem orderTwoFullMatch {q : ℕ} {X : Type*} [Fintype X] (mega : Fin q)
    (p : Fin q → X → ℝ) (k t δ : ℝ)
    (hdisj : ∀ a b, a ≠ b → ∀ x, p a x * p b x = 0)
    (hsingle : ∀ a, a ≠ mega → ∑ x, (p a x)^2 = 1)
    (hmega : (∑ x, (p mega x)^2) = (1 - t)^2 / k + t^2 / 2352) :
    ∑ x, pairAgreement δ (fun a => p a x) =
      (1 - δ) / q * ((q : ℝ) - 1 + (1 - t)^2 / k + t^2 / 2352) := by
  classical
  have hleaf (x : X) :
      pairAgreement δ (fun a => p a x) = ((1 - δ) / q) * ∑ a, (p a x)^2 := by
    unfold pairAgreement
    have h (a b : Fin q) : letterPairWeight q δ a b * (p a x * p b x) =
        if a = b then ((1 - δ) / q) * (p a x)^2 else 0 := by
      by_cases hab : a = b
      · subst b
        simp [letterPairWeight, pow_two]
      · simp [hab, hdisj a b hab x]
    simp only [h, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  simp_rw [hleaf, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcase (a : Fin q) : (∑ x, (p a x)^2) = 1 +
      if a = mega then (1 - t)^2 / k + t^2 / 2352 - 1 else 0 := by
    by_cases ha : a = mega
    · subst a
      rw [hmega, if_pos rfl]
      ring
    · simp [ha, hsingle a ha]
  simp_rw [hcase]
  apply congrArg (fun total : ℝ => ((1 - δ) / q) * total)
  simp [Finset.sum_add_distrib]
  ring

private theorem letterPairWeight_normalized {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    ∑ a : Fin q × Fin q, letterPairWeight q δ a.1 a.2 = 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq₀ := (zero_lt_one.trans hq').ne'
  have h := pairAgreement_eq hq δ (fun _ => 1)
  have he : ∑ _ : Fin q, (1 : ℝ) = q := by simp
  simp only [pairAgreement, mul_one, he, div_self hq₀, one_pow] at h
  rw [Fintype.sum_prod_type, h]
  field_simp [hq₀, (sub_pos.mpr hq').ne']
  <;> ring

/-- The exact Laplace transform and both agreement probabilities for
the actual many-to-one order-two partition. -/
theorem orderTwoActualLaplace {q : ℕ} (hq : 2 ≤ q) (hq₀ : 0 < q) (hq₂ : q ≤ 49)
    {t δ : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (θ : ℝ) :
    let p := orderTwoConditionalMass hq₀ t
    let φ := retainedLetter hq₀
    let u (x : Fin 49 × Fin 49) := p (φ x) x
    let μ (z : (Fin 49 × Fin 49) × (Fin 49 × Fin 49)) :=
      auxiliaryJetPairMass δ φ u z.1 z.2
    let b := 1 - 2 * t / q + (1 - δ) * 49 * t ^ 2 / (48 * q)
    let c := (1 - δ) / q * ((q : ℝ) - 1 + (1 - t)^2 / ((50 - q : ℕ) : ℝ) + t^2 / 2352)
    (∑ z, μ z) = 1 ∧ 0 ≤ c ∧ c ≤ b ∧ b ≤ 1 ∧
      (∑ z, μ z * pairTilt 49 θ 2 (prefixLengthTwo z.1 z.2)) = orderTwoLaplace b c θ := by
  dsimp only
  let X := Fin 49 × Fin 49
  let p := orderTwoConditionalMass hq₀ t
  let φ := retainedLetter hq₀
  let u (x : X) := p (φ x) x
  let μ (z : X × X) := auxiliaryJetPairMass δ φ u z.1 z.2
  let letterLaw (a : Fin q × Fin q) := letterPairWeight q δ a.1 a.2
  let b := 1 - 2 * t / q + (1 - δ) * 49 * t ^ 2 / (48 * q)
  let c := (1 - δ) / q * ((q : ℝ) - 1 + (1 - t)^2 / ((50 - q : ℕ) : ℝ) + t^2 / 2352)
  have hp (a : Fin q) (x : X) (hx : φ x ≠ a) : p a x = 0 :=
    orderTwoConditionalMass_zero hq₀ t a x hx
  have haux (x y : X) : μ (x, y) = liftedPairLaw letterLaw p x y := by
    rw [liftedPairLaw_eq_of_function letterLaw p φ hp x y]
    dsimp only [μ, letterLaw, u, auxiliaryJetPairMass, letterPairWeight]
    by_cases h : φ x = φ y
    · simp only [if_pos h, if_neg (show ¬ φ x ≠ φ y from fun hn => hn h), div_eq_mul_inv]
    · simp only [if_neg h, if_pos h, div_eq_mul_inv, mul_inv]
      ring
  have hmass : ∑ z, μ z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [haux]
    exact liftedPairLaw_sum letterLaw p (letterPairWeight_normalized hq δ)
      (orderTwoConditionalMass_sum hq₀ hq₂ t)
  have hv₁ (x y : X) : 1 ≤ prefixLengthTwo x y ↔ x.1 = y.1 := by
    by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
      simp [prefixLengthTwo, h₁, h₂]
  have hv₂ (x y : X) : prefixLengthTwo x y = 2 ↔ x = y := prefixLengthTwo_eq_two x y
  have hb : (∑ z, if 1 ≤ prefixLengthTwo z.1 z.2 then μ z else 0) = b := by
    rw [Fintype.sum_prod_type]
    simp_rw [hv₁, haux]
    rw [liftedPairLaw_agreement letterLaw p Prod.fst]
    have hcell (j : Fin 49) (a : Fin q) :
        (∑ x ∈ Finset.univ.filter (fun x : X => x.1 = j), p a x) =
          orderTwoPrefix (largeBucket hq₀) t j a := orderTwoConditionalMass_prefixCell hq₀ hq₂ t a j
    have hgroup (j : Fin 49) :
        (∑ a : Fin q × Fin q, letterLaw a *
          (∑ x ∈ Finset.univ.filter (fun x : X => x.1 = j), p a.1 x) *
          (∑ y ∈ Finset.univ.filter (fun y : X => y.1 = j), p a.2 y)) =
        pairAgreement δ (orderTwoPrefix (largeBucket hq₀) t j) := by
      simp_rw [hcell]
      rw [Fintype.sum_prod_type]
      simp only [letterLaw, pairAgreement, mul_assoc]
    exact (Finset.sum_congr rfl fun j _ => hgroup j).trans (orderTwoFirstMatch hq (largeBucket hq₀) t δ)
  have hc : (∑ z, if prefixLengthTwo z.1 z.2 = 2 then μ z else 0) = c := by
    rw [Fintype.sum_prod_type]
    simp_rw [hv₂, haux, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hμ (x : X) : liftedPairLaw letterLaw p x x = pairAgreement δ (fun a => p a x) := by
      simp only [liftedPairLaw, Fintype.sum_prod_type, letterLaw, pairAgreement, mul_assoc]
    simp_rw [hμ]
    apply orderTwoFullMatch (largeBucket hq₀) p ((50 - q : ℕ) : ℝ) t δ
    · intro a a' hneq x
      by_cases hx : φ x = a
      · have hy : φ x ≠ a' := fun h => hneq (hx.symm.trans h)
        rw [hp a' x hy, mul_zero]
      · rw [hp a x hx, zero_mul]
    · intro a ha
      simpa only [if_neg ha, p] using orderTwoConditionalMass_sq hq₀ hq₂ t a
    · simpa only [p, if_true] using orderTwoConditionalMass_sq hq₀ hq₂ t (largeBucket hq₀)
  have hμ₀ (z : X × X) : 0 ≤ μ z := by
    rw [show μ z = liftedPairLaw letterLaw p z.1 z.2 from haux z.1 z.2]
    apply Finset.sum_nonneg
    intro a _
    have hLetter : 0 ≤ letterLaw a := by
      dsimp [letterLaw, letterPairWeight]
      split_ifs
      · exact div_nonneg (sub_nonneg.mpr hδ₁) (Nat.cast_nonneg _)
      · exact div_nonneg hδ₀ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ q by omega))))
    exact mul_nonneg (mul_nonneg hLetter (orderTwoConditionalMass_nonneg hq₀ ht₀ ht₁ _ _))
      (orderTwoConditionalMass_nonneg hq₀ ht₀ ht₁ _ _)
  have hv (z : X × X) : prefixLengthTwo z.1 z.2 ≤ 2 := by
    unfold prefixLengthTwo
    split_ifs <;> norm_num
  have hcb : c ≤ b := by
    rw [← hc, ← hb]
    apply Finset.sum_le_sum
    intro z _
    by_cases h : prefixLengthTwo z.1 z.2 = 2
    · simp [h]
    · simp only [if_neg h]
      split_ifs <;> simp [hμ₀]
  have hb₁ : b ≤ 1 := by
    rw [← hb, ← hmass]
    exact Finset.sum_le_sum fun z _ => by split_ifs <;> simp [hμ₀]
  have hc₀ : 0 ≤ c := by
    rw [← hc]
    exact Finset.sum_nonneg fun z _ => by split_ifs <;> simp [hμ₀]
  have hW := pairTilt_sum_eq_orderTwoLaplace μ hmass (fun z => prefixLengthTwo z.1 z.2) hv θ
  rw [hb, hc] at hW
  exact ⟨hmass, hc₀, hcb, hb₁, hW⟩

/-- Lemma 2 for the concrete alphabet restriction, once the divisor-class
ensemble supplies its single and pair estimates from Lemma 1. -/
theorem orderTwoActualRate {q : ℕ} (hq : 2 ≤ q) (hq₀ : 0 < q) (hq₂ : q ≤ 49)
    {t δ Δ θ : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hδ : 0 < δ)
    (hδq : δ < 1 - 1 / (q : ℝ)) (hθ : 0 ≤ θ)
    (n : ℕ → ℕ) (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (hn₀ : ∀ k, 0 < n k)
    (Ω : ℕ → Type*) [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    (C : (k : ℕ) → Ω k → Finset (Fin (n k) → Fin 49 × Fin 49))
    (μ : (k : ℕ) → Ω k → ℝ) (hμ : ∀ k ω, 0 ≤ μ k ω) (hprob : ∀ k, ∑ ω, μ k ω = 1)
    (errS errP : ℕ → ℝ)
    (heS : Filter.Tendsto errS Filter.atTop (nhds 0)) (heP : Filter.Tendsto errP Filter.atTop (nhds 0)) :
    let L := Real.log 49
    let H := Real.qaryEntropy q δ
    let h := ((1 - t) * Real.log (((50 - q : ℕ) : ℝ) / (1 - t)) + t * Real.log (2352 / t)) / q
    let a₀ := (13/6 : ℝ) - (H + h) / L
    let a := a₀ + Δ * (Real.log q / L)
    let b := 1 - 2 * t / q + (1 - δ) * 49 * t ^ 2 / (48 * q)
    let c := (1 - δ) / q * ((q : ℝ) - 1 + (1 - t)^2 / ((50 - q : ℕ) : ℝ) + t^2 / 2352)
    let π (k : ℕ) := Real.exp ((n k : ℝ) * ((a - 13/6) * L + errS k))
    let F (k : ℕ) := Real.exp ((n k : ℝ) * ((a - 13/6) * L + a * θ + errP k))
    Δ * Real.log q * (1 + θ / L) + laplacePhase a₀ b c θ < 0 →
    (∀ k x, (∑ ω, if x ∈ C k ω then μ k ω else 0) = π k) →
    (∀ k x y, x ≠ y → (∑ ω, if x ∈ C k ω ∧ y ∈ C k ω then μ k ω else 0) ≤
      π k * F k * ∏ i, pairTilt 49 θ 2 (prefixLengthTwo (x i) (y i))) →
    qaryGvRate q δ + Δ ≤ floorCodeRate q δ := by
  dsimp only
  intro hphase hsingle hpair
  let φ := retainedLetter hq₀
  let u (x : Fin 49 × Fin 49) := orderTwoConditionalMass hq₀ t (φ x) x
  let P := orderTwoJetLaw hq₀ hq₂ ht₀ ht₁
  have hδ₁ : δ ≤ 1 := by
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq₀
    linarith [one_div_pos.mpr hqp]
  have ⟨_, hC₀, hCB, hB, hW⟩ := orderTwoActualLaplace hq hq₀ hq₂ ht₀ ht₁ hδ.le hδ₁ θ
  have hpos := orderTwoLaplace_pos hB hC₀ hCB hθ
  have hEnt := orderTwoJetLaw_conditionalEntropy hq₀ hq₂ ht₀ ht₁
  have h := orderTwoRateFromUniformPairEstimate (Δ := Δ) hq hδ hδq hθ n hn hn₀ Ω C μ hμ hprob
    prefixLengthTwo φ u (fun x => orderTwoConditionalMass_nonneg hq₀ ht₀ ht₁ (φ x) x)
    P (fun _ => rfl) errS errP heS heP
  dsimp only at h
  rw [hEnt, hW] at h
  exact h hpos hphase hsingle hpair

open scoped Classical in
/-- The order-two rate criterion applied to the randomized codes from
the divisor classes, with the tower's finite counts and zeta limits as inputs. -/
theorem orderTwoRateFromDivisorClasses {q : ℕ} (hq : 2 ≤ q) (hq₂ : q ≤ 49)
    {t δ Δ θ : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hδ : 0 < δ)
    (hδq : δ < 1 - 1 / (q : ℝ)) (hθ : 0 < θ)
    {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] (alphabet : K ≃ Fin 49)
    (n m g : ℕ → ℕ) (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hn₀ : ∀ k, 0 < n k) (hmg : ∀ k, g k ≤ m k)
    (hg : Filter.Tendsto (fun k => (g k : ℝ) / n k) Filter.atTop (nhds (1/6)))
    (Class : ℕ → Type*) [∀ k, Fintype (Class k)] [∀ k, Nonempty (Class k)]
    (F : ∀ k, Class k → Type*) [∀ k c, Fintype (F k c)] [∀ k c, AddCommGroup (F k c)]
    (ev : ∀ k c, F k c →+ (Fin (n k) → K × K))
    (hev : ∀ k c, Function.Injective (ev k c))
    (hDimension : ∀ k c, Fintype.card (F k c) = 49 ^ (m k - g k + 1))
    (Z : ℕ → ℝ) (hZ : ∀ k, 0 < Z k)
    (A : ∀ k, (Fin (n k) → ℕ) → ℕ → ℝ) (hA : ∀ k v j, 0 ≤ A k v j) :
    let L := Real.log 49
    let H := Real.qaryEntropy q δ
    let h := ((1 - t) * Real.log (((50 - q : ℕ) : ℝ) / (1 - t)) + t * Real.log (2352 / t)) / q
    let a₀ := (13/6 : ℝ) - (H + h) / L
    let a := a₀ + Δ * (Real.log q / L)
    let b := 1 - 2 * t / q + (1 - δ) * 49 * t ^ 2 / (48 * q)
    let c := (1 - δ) / q * ((q : ℝ) - 1 + (1 - t)^2 / ((50 - q : ℕ) : ℝ) + t^2 / 2352)
    let J (k : ℕ) : ℝ := Fintype.card (Class k)
    Filter.Tendsto (fun k => (m k : ℝ) / n k) Filter.atTop (nhds a) →
    Filter.Tendsto (fun k => Real.log (Z k) / n k) Filter.atTop
      (nhds (-Real.log (1 - Real.exp (-θ) / 49))) →
    Filter.Tendsto (fun k => Real.log (J k) / n k) Filter.atTop
      (nhds ((1/6) * Real.log 49 - Real.log (1 - 1 / 49))) →
    (∀ k (v : Fin (n k) → ℕ), (∀ i, v i ≤ 2) →
      (∑ c, (Fintype.card {f : F k c // f ≠ 0 ∧
        ∀ i, prefixLengthTwo (ev k c f i) 0 = v i} : ℝ)) / J k =
        (49 - 1) / J k * if (∑ i, v i) ≤ m k then A k v (m k - ∑ i, v i) else 0) →
    (∀ k (v : Fin (n k) → ℕ), (∀ i, v i ≤ 2) → Summable (fun j => A k v j * (Real.exp (-θ) / 49) ^ j) ∧
      (∑' j, A k v j * (Real.exp (-θ) / 49) ^ j) =
        Z k * (1 - Real.exp (-θ) / 49) ^ (n k - (Finset.univ.filter (fun i => v i = 2)).card)) →
    Δ * Real.log q * (1 + θ / L) + laplacePhase a₀ b c θ < 0 →
    qaryGvRate q δ + Δ ≤ floorCodeRate q δ := by
  dsimp only
  intro hm hz hj hcounts hseries hphase
  let Ω (k : ℕ) := Class k × (Fin (n k) → JetShuffle K)
  letI (k : ℕ) : Nonempty (Ω k) := ⟨(Classical.choice (inferInstance : Nonempty (Class k)),
    fun _ => (Equiv.refl K, fun _ => Equiv.refl K))⟩
  let code (k : ℕ) (ω : Ω k) :=
    (((Finset.univ : Finset (F k ω.1)).image (ev k ω.1)).image (shuffleWord ω.2)).map
      (jetWordRelabel alphabet).toEmbedding
  let μ (k : ℕ) (_ : Ω k) : ℝ := 1 / Fintype.card (Ω k)
  have hnR : Filter.Tendsto (fun k => (n k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨errSingle, errPair, hs₀, hp₀, hμ, hprob, hsingle, hpair⟩ :=
    divisorEnsemble_membershipExponents alphabet hθ n m g hnR hn₀ hmg hm hg
      Class F ev hev hDimension Z hZ A hA hz hj hcounts hseries
  exact orderTwoActualRate hq (by omega) hq₂ ht₀ ht₁ hδ hδq hθ.le n hn hn₀
    Ω code μ hμ hprob errSingle errPair hs₀ hp₀ hphase hsingle hpair

open scoped Classical in
/-- Lemma 2 (exact Laplace criterion) instantiated on an optimal
Drinfeld–Vlăduţ tower over $\mathbb{F}_{49}$. -/
theorem orderTwoRate_of_tower (T : OrderTwoTower) {q : ℕ} (hq : 2 ≤ q) (hq₂ : q ≤ 49)
    {t δ Δ θ : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hδ : 0 < δ)
    (hδq : δ < 1 - 1 / (q : ℝ)) (hθ : 0 < θ) :
    let L := Real.log 49
    let h := orderTwoAverageConditionalEntropy q t
    let a₀ := orderTwoCriticalDegree q h δ
    let a := a₀ + Δ * (Real.log q / L)
    let b := firstPrefixMass q t δ
    let c := fullJetMass q t δ
    a ∈ Set.Ioo (1 / 3) 2 →
    Δ * Real.log q * (1 + θ / L) + laplacePhase a₀ b c θ < 0 →
    qaryGvRate q δ + Δ ≤ floorCodeRate q δ := by
  dsimp only
  intro ha hphase
  let L := Real.log 49
  let h := orderTwoAverageConditionalEntropy q t
  let a₀ := orderTwoCriticalDegree q h δ
  let a := a₀ + Δ * (Real.log q / L)
  obtain ⟨k₀, hm, errSingle, errPair, hs₀, hp₀, hn₀, hμ, hprob, hsingle, hpair⟩ :=
    T.asymptoticPairRatio ha.1 ha.2 hθ
  let n (k : ℕ) := T.N (k + k₀) 0
  let m (k : ℕ) := ⌊a * (n k : ℝ)⌋₊
  let Ω (k : ℕ) := T.Class (k + k₀) (m k) (hm k) × (Fin (n k) → JetShuffle T.K)
  letI (k : ℕ) : Nonempty (Ω k) := ⟨(Classical.choice (inferInstance : Nonempty _),
    fun _ => (Equiv.refl T.K, fun _ => Equiv.refl T.K))⟩
  let code (k : ℕ) (ω : Ω k) :=
    (((Finset.univ : Finset (T.F (k + k₀) (m k) (hm k) ω.1)).image
      (T.ev (k + k₀) (m k) (hm k) ω.1)).image (shuffleWord ω.2)).map
      (jetWordRelabel T.alphabet).toEmbedding
  let μ (k : ℕ) (_ : Ω k) : ℝ := 1 / Fintype.card (Ω k)
  have hn : Filter.Tendsto n Filter.atTop Filter.atTop :=
    T.rationalPlaces_tendsto_atTop.comp (Filter.tendsto_add_atTop_nat k₀)
  exact orderTwoActualRate hq (by omega) hq₂ ht₀ ht₁ hδ hδq hθ.le n hn hn₀
    Ω code μ hμ hprob errSingle errPair hs₀ hp₀ hphase hsingle hpair

/-- Lemma 2 (drift corollary): whenever $a_0 \in (1/3, 2)$ and $E > a_0$,
the order-two tower strictly beats the $q$-ary GV bound at $\delta$. -/
theorem orderTwoStrictBeat_of_tower (T : OrderTwoTower) {q : ℕ} (hq : 2 ≤ q) (hq₂ : q ≤ 49)
    {t δ : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hδ : 0 < δ) (hδq : δ < 1 - 1 / (q : ℝ)) :
    let h := orderTwoAverageConditionalEntropy q t
    let a₀ := orderTwoCriticalDegree q h δ
    let b := firstPrefixMass q t δ
    let c := fullJetMass q t δ
    a₀ ∈ Set.Ioo (1 / 3) 2 →
    a₀ < b + (49 / 48) * c →
    qaryGvRate q δ < floorCodeRate q δ := by
  dsimp only
  intro ha₀ hdrift
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hL : 0 < Real.log 49 := Real.log_pos (by norm_num)
  obtain ⟨Δ, θ, hΔ, hθ, hab, hneg⟩ := laplaceCriterion_of_drift hq' hL ha₀ hdrift
  exact (lt_add_of_pos_right (qaryGvRate q δ) hΔ).trans_le
    (orderTwoRate_of_tower T hq hq₂ ht₀ ht₁ hδ hδq hθ hab hneg)

/-- Theorem 1(a)–(b): for each $q \in \{41, 42, 43, 44, 45\}$, given an optimal
Drinfeld–Vlăduţ tower over $\mathbb{F}_{49}$ and the six outward-rounded rational
interval certificates, the $q$-ary GV bound is strictly beaten across
$[\delta_{\min}, \delta_{\max}]$ and beaten by at least $\Delta_q$ at
$\delta_{\mathrm{peak}}$. -/
theorem theorem1_peakRateRows (T : OrderTwoTower) (i : Fin 5) :
    let row := peakRateRow i
    let q := row.q
    let t : ℝ := 95 / 1000
    let h := orderTwoAverageConditionalEntropy q t
    let a₀ := orderTwoCriticalDegree q h
    let b := firstPrefixMass q t
    let c := fullJetMass q t
    let phase (δ Δ θ : ℝ) := Δ * Real.log q * (1 + θ / Real.log 49) +
      laplacePhase (a₀ δ) (b δ) (c δ) θ
    1 / 3 < a₀ row.right → a₀ row.left < 2 →
    phase row.left (1 / 10^11) (1 / 10^5) < 0 →
    phase row.right (1 / 10^11) (1 / 10^5) < 0 →
    a₀ row.peak + row.gain * (Real.log q / Real.log 49) ∈ Set.Ioo (1 / 3) 2 →
    phase row.peak row.gain row.tilt < 0 →
    (∀ δ ∈ Set.Icc row.left row.right, qaryGvRate q δ < floorCodeRate q δ) ∧
      qaryGvRate q row.peak + row.gain ≤ floorCodeRate q row.peak := by
  dsimp only
  intro hA₁ hA₂ hleft hright hpeak hpeakNeg
  have hq : 2 ≤ (peakRateRow i).q := by fin_cases i <;> norm_num [peakRateRow]
  have hq₀ : 0 < (peakRateRow i).q := by omega
  have hq₂ : (peakRateRow i).q ≤ 49 := by fin_cases i <;> norm_num [peakRateRow]
  have ht₀ : (0 : ℝ) ≤ 95 / 1000 := by norm_num
  have ht₁ : (95 / 1000 : ℝ) ≤ 1 := by norm_num
  have hlo : (0 : ℝ) ≤ (peakRateRow i).left := by fin_cases i <;> norm_num [peakRateRow]
  have hhi : (peakRateRow i).right ≤ 1 := by fin_cases i <;> norm_num [peakRateRow]
  refine peakRateRow_bounds i ?_ ?_ hA₁ hA₂ hleft hright hpeak hpeakNeg
  · intro δ hδ Δ θ _hΔ hθ ha hneg
    exact orderTwoRate_of_tower T hq hq₂ ht₀ ht₁ hδ.1 hδ.2 hθ ha hneg
  · intro δ hδ
    have hδ₀ : 0 ≤ δ := hlo.trans hδ.1
    have hδ₁ : δ ≤ 1 := hδ.2.trans hhi
    obtain ⟨_, hc₀, hcb, hb₁, _⟩ := orderTwoActualLaplace hq hq₀ hq₂ ht₀ ht₁ hδ₀ hδ₁ 0
    exact ⟨hb₁, hc₀, hcb⟩

/-- Corollary 1: $q^* \le 41$, given an optimal Drinfeld–Vlăduţ tower over
$\mathbb{F}_{49}$ and the exact rational peak certificate at $q = 41$. -/
theorem corollary1_gvThreshold_le_41 (T : OrderTwoTower) :
    let t : ℝ := 95 / 1000
    let δ : ℝ := 451 / 1000
    let Δ : ℝ := 268 / 10^10
    let θ : ℝ := 84 / 100000
    let h := orderTwoAverageConditionalEntropy 41 t
    let a₀ := orderTwoCriticalDegree 41 h δ
    let b := firstPrefixMass 41 t δ
    let c := fullJetMass 41 t δ
    a₀ + Δ * (Real.log 41 / Real.log 49) ∈ Set.Ioo (1 / 3) 2 →
    Δ * Real.log 41 * (1 + θ / Real.log 49) + laplacePhase a₀ b c θ < 0 →
    gvAlphabetThreshold ≤ 41 := by
  dsimp only
  intro ha hneg
  have hrate := orderTwoRate_of_tower T (q := 41) (by norm_num) (by norm_num)
    (t := 95 / 1000) (δ := 451 / 1000) (Δ := 268 / 10^10) (θ := 84 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hneg
  have hstrict : qaryGvRate 41 (451 / 1000) < floorCodeRate 41 (451 / 1000) :=
    (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 268 / 10^10)).trans_le hrate
  exact gvAlphabetThreshold_le_of_41 (by constructor <;> norm_num) hstrict

run_cmd do
  for result in #[``zetaAsymptoticsFromRoots, ``zetaAsymptoticsFromPointCounts,
      ``OrderTwoTower.zetaLimits, ``OrderTwoTower.rationalPlaces_tendsto_atTop,
      ``OrderTwoTower.ev_injective, ``OrderTwoTower.finitePairRatio,
      ``OrderTwoTower.asymptoticPairRatio,
      ``exactDifferenceCount_of_principalData, ``averagedJetCode_from_effectiveDivisors,
      ``removeDegreeOneFactor_of_recurrence,
      ``orderTwoRate_of_tower, ``orderTwoStrictBeat_of_tower,
      ``peakRateRow_bounds, ``theorem1_peakRateRows, ``corollary1_gvThreshold_le_41,
      ``treeLevelThreshold, ``orderTwoFirstMatch, ``orderTwoFullMatch, ``tierEntropyLogSum,
      ``unallocatedTierLeaves_counterexample, ``simplexScore_eq, ``twoValueSimplexLemma,
      ``affineMargin_nonneg_of_endpoints, ``admissibleDrift_of_endpoints, ``affineMargin_global_upper,
      ``geometricTierCorrection, ``orderOne41_bound, ``prescribed40_bounds, ``prescribed40_extra_orderTwo_bound,
      ``typeRestricted_pairRatio, ``expurgatedEnsemble, ``floorRateFromNegativeExponent, ``gvAlphabetThreshold_le_of_41,
      ``exists_roundedTypeSequence, ``logTypeClass_tendsto, ``pairWeight_tensor, ``auxiliaryJetPairMass_lower,
      ``auxiliaryMassExponent_tendsto, ``laplaceExponent_identities,
      ``inverseJetShellProduct, ``pairRatio_coefficient_bound, ``pairRatio_prefactor_tendsto,
      ``pairRatioPrefactor_log, ``logJetInclusion_tendsto, ``pairTilt_phase_positive,
      ``pairTilt_sum_eq_orderTwoLaplace, ``orderTwoRateFromUniformPairEstimate,
      ``orderTwoJetLaw_conditionalEntropy, ``orderTwoActualLaplace, ``orderTwoActualRate,
      ``orderTwoRateFromDivisorClasses,
      ``properPrefixShell_card, ``fullPrefixShell_iff, ``generalInverseJetShellProduct,
      ``poleObjective_infimum, ``poleProfile_cancellation,
      ``poleObjective_of_zetaLimits, ``poleObjective_of_coefficientBound,
      ``generalJetShell_logLimit, ``polePairExponent_leftLimit,
      ``poleDrift_eq_prefixTail, ``eventually_poleCondition,
      ``poleCondition_badProbability_le, ``poleCondition_badProbability_tendsto_zero,
      ``poleBound_nonnegative,
      ``orderTwoLaplace_formula, ``laplacePhase_at_zero, ``laplacePhase_curvature,
      ``laplaceCriterion_of_drift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41

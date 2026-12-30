import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Entropy

/-!
# Auxiliary Secrecy Lemmas (Lemmas 1 and 2)

Formalizes the two auxiliary secrecy lemmas used in the alternating-reserve
oblivious transfer achievability proof:
- Lemma 1 (`subdist_leftover_hash_lemma`): Subdistribution two-universal Leftover Hash Lemma.
- Lemma 2 (`condEntropy_continuity_uniform`): Continuity of conditional entropy relative to
  a uniform target marginal `U_S ⊗ P_V`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

/-! ### Concavity and basic properties of `binaryEntropy` -/

lemma negPLogP_eq_div (x : ℝ) (hx : 0 ≤ x) :
    negPLogP x = Real.negMulLog x / Real.log 2 := by
  unfold negPLogP log2 Real.negMulLog
  by_cases h0 : x = 0
  · subst h0; simp
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    rw [if_neg (not_le.mpr hpos)]
    ring

lemma binaryEntropy_eq_negMulLog (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryEntropy x = (Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2 := by
  unfold binaryEntropy
  rw [negPLogP_eq_div x hx0, negPLogP_eq_div (1 - x) (by linarith), ← add_div]

lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    Real.strictConcaveOn_negMulLog.concaveOn.subset (fun _ hx => hx.1) (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hcomb : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
      simp only [smul_eq_mul]; nlinarith
    have := h1.2 hx' hy' ha hb hab
    rw [hcomb] at this
    exact this
  have h3 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x => (Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2) := by
    simpa [div_eq_inv_mul] using (h1.add h2).smul (inv_nonneg.mpr (le_of_lt hlog2))
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  rw [binaryEntropy_eq_negMulLog x hx.1 hx.2,
      binaryEntropy_eq_negMulLog y hy.1 hy.2,
      binaryEntropy_eq_negMulLog (a • x + b • y) hxy.1 hxy.2]
  exact h3.2 hx hy ha hb hab

lemma binaryEntropy_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binaryEntropy x := by
  have hB : shannonEntropy (ProbDist.bernoulli x hx0 hx1) = binaryEntropy x := by
    unfold shannonEntropy binaryEntropy ProbDist.bernoulli
    simp [Fintype.sum_bool]
  rw [← hB]
  exact shannonEntropy_nonneg _

lemma binaryEntropy_symm (x : ℝ) : binaryEntropy (1 - x) = binaryEntropy x := by
  unfold binaryEntropy
  ring_nf

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  unfold binaryEntropy negPLogP log2
  simp

lemma binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  unfold binaryEntropy negPLogP log2
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h1, if_neg (by norm_num), one_div, Real.log_inv]
  field_simp [hlog2]
  ring

lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

lemma probDist_map_congr {α β : Type*} [Fintype α] [Fintype β]
    {f g : α → β} (h : ∀ a, f a = g a) (P : ProbDist α) :
    P.map f = P.map g := by
  have : f = g := funext h
  rw [this]

lemma probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) :
    P.map id = P := by
  classical
  refine probDist_ext fun a => ?_
  unfold ProbDist.map
  dsimp only [id_eq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : β → γ) (P : ProbDist α) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  refine probDist_ext fun c => ?_
  unfold ProbDist.map
  dsimp only [Function.comp_apply]
  have h1 : ∀ b : β,
      (if g b = c then ∑ a : α, if f a = b then P.pmf a else 0 else 0) =
        ∑ a : α, if g b = c ∧ f a = b then P.pmf a else 0 := by
    intro b
    by_cases hgb : g b = c
    · simp only [hgb, true_and, ↓reduceIte]
    · simp [hgb]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_fst_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.fst = P.map Prod.fst := by
  classical
  refine probDist_ext fun a => ?_
  unfold ProbDist.fst ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ => by simp [ha']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_snd_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  classical
  refine probDist_ext fun b => ?_
  unfold ProbDist.snd ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; exact Finset.sum_eq_zero fun a _ => by simp [hb']
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Lemma 1: Subdistribution Two-Universal Leftover Hash Lemma -/

/-- Subdistribution hashed joint table `q_hash(y, u, k) = (1/|K|) ∑_{z : F_k(z) = y} q(z, u)`. -/
noncomputable def subdistHash {Z U K : Type*} [Fintype Z] [Fintype K] {ℓ : ℕ}
    (q : Z → U → ℝ) (F : K → Z → Fin (2 ^ ℓ)) (y : Fin (2 ^ ℓ)) (u : U) (k : K) : ℝ :=
  (1 / (Fintype.card K : ℝ)) * ∑ z : Z, if F k z = y then q z u else 0

/-- Target uniform subdistribution table `q_unif(y, u, k) = (2^{-ℓ}/|K|) ∑_z q(z, u)`. -/
noncomputable def subdistUnif {Z U K : Type*} [Fintype Z] [Fintype K] {ℓ : ℕ}
    (q : Z → U → ℝ) (_y : Fin (2 ^ ℓ)) (u : U) (_k : K) : ℝ :=
  (((2 : ℝ) ^ ℓ)⁻¹ / (Fintype.card K : ℝ)) * ∑ z : Z, q z u

/-- **Lemma 1 (`lem:lhl`, Subdistribution Two-Universal Leftover Hash Lemma)**:
    For any nonnegative subdistribution `q(z, u)` on `Z × U` with `∑_{z, u} q(z, u) ≤ 1`
    and any two-universal hash family `{F_k : Z → {0,1}^ℓ}_{k ∈ K}`,
    `½ ∑_{y, u, k} |q_hash(y, u, k) - q_unif(y, u, k)| ≤ ½ √(2^ℓ ∑_u max_z q(z, u))`. -/
theorem subdist_leftover_hash_lemma {Z U K : Type*}
    [Fintype Z] [Fintype U] [Fintype K] [Nonempty Z] [Nonempty K] {ℓ : ℕ}
    (q : Z → U → ℝ) (hq_nonneg : ∀ z u, 0 ≤ q z u)
    (hq_sum : ∑ z : Z, ∑ u : U, q z u ≤ 1)
    (F : K → Z → Fin (2 ^ ℓ))
    (h2u : ∀ z z' : Z, z ≠ z' →
      ((Finset.univ.filter (fun k : K => F k z = F k z')).card : ℝ) / (Fintype.card K : ℝ) ≤
        ((2 : ℝ) ^ ℓ)⁻¹) :
    (1 / 2 : ℝ) * ∑ y : Fin (2 ^ ℓ), ∑ u : U, ∑ k : K,
        |subdistHash q F y u k - subdistUnif (K := K) q y u k| ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ℓ *
        ∑ u : U, Finset.univ.sup' Finset.univ_nonempty (fun z => q z u)) := by
  classical
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  -- Step 1: Bound the per-u L1 distance using L2 collision bound + Cauchy-Schwarz
  have h_per_u : ∀ u : U,
      ∑ y : Fin (2 ^ ℓ), ∑ k : K,
          |subdistHash q F y u k - subdistUnif (K := K) q y u k| ≤
        Real.sqrt ((2 : ℝ) ^ ℓ * ∑ z : Z, (q z u) ^ 2) := by
    intro u
    let qu : ℝ := ∑ z : Z, q z u
    let qH : Fin (2 ^ ℓ) → K → ℝ := fun y k => ∑ z : Z, if F k z = y then q z u else 0
    -- Compute L2 sum over (y, k)
    have hL2 :
        ∑ k : K, ∑ y : Fin (2 ^ ℓ), (qH y k - ((2 : ℝ) ^ ℓ)⁻¹ * qu) ^ 2 ≤
          (Fintype.card K : ℝ) * ∑ z : Z, (q z u) ^ 2 := by
      have hexpand : ∀ k : K,
          ∑ y : Fin (2 ^ ℓ), (qH y k - ((2 : ℝ) ^ ℓ)⁻¹ * qu) ^ 2 =
            (∑ z : Z, ∑ z' : Z, if F k z = F k z' then q z u * q z' u else 0) -
              ((2 : ℝ) ^ ℓ)⁻¹ * qu ^ 2 := by
        intro k
        have hsum_qH : ∑ y : Fin (2 ^ ℓ), qH y k = qu := by
          dsimp only [qH, qu]
          rw [Finset.sum_comm]
          simp
        have hsum_sq : ∑ y : Fin (2 ^ ℓ), (qH y k) ^ 2 =
            ∑ z : Z, ∑ z' : Z, if F k z = F k z' then q z u * q z' u else 0 := by
          have h1 : ∀ y : Fin (2 ^ ℓ), (qH y k) ^ 2 =
              ∑ z : Z, ∑ z' : Z,
                (if F k z = y then q z u else 0) * (if F k z' = y then q z' u else 0) := by
            intro y
            rw [sq, Finset.sum_mul_sum]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_eq_single (F k z)]
          · by_cases h : F k z' = F k z
            · simp [h, eq_comm]
            · have h' : F k z ≠ F k z' := Ne.symm h
              simp [h, h']
          · intro y _ hy
            simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hcard_y : (∑ _y : Fin (2 ^ ℓ), (((2 : ℝ) ^ ℓ)⁻¹ * qu) ^ 2) =
            ((2 : ℝ) ^ ℓ)⁻¹ * qu ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          field_simp [ne_of_gt h2l_pos]
        calc ∑ y : Fin (2 ^ ℓ), (qH y k - ((2 : ℝ) ^ ℓ)⁻¹ * qu) ^ 2
            = (∑ y : Fin (2 ^ ℓ), (qH y k) ^ 2) -
                2 * (((2 : ℝ) ^ ℓ)⁻¹ * qu) * (∑ y : Fin (2 ^ ℓ), qH y k) +
                ∑ _y : Fin (2 ^ ℓ), (((2 : ℝ) ^ ℓ)⁻¹ * qu) ^ 2 := by
              simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              congr 1; congr 1
              rw [Finset.mul_sum (a := 2 * (((2 : ℝ) ^ ℓ)⁻¹ * qu))]
              exact Finset.sum_congr rfl fun y _ => by ring
          _ = (∑ z : Z, ∑ z' : Z, if F k z = F k z' then q z u * q z' u else 0) -
                ((2 : ℝ) ^ ℓ)⁻¹ * qu ^ 2 := by
              rw [hsum_sq, hsum_qH, hcard_y]; ring
      simp_rw [hexpand]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      -- Swap sum over k inside (z, z')
      have hswap :
          (∑ k : K, ∑ z : Z, ∑ z' : Z, if F k z = F k z' then q z u * q z' u else 0) =
            ∑ z : Z, ∑ z' : Z,
              (q z u * q z' u) *
                ((Finset.univ.filter (fun k : K => F k z = F k z')).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      rw [hswap]
      -- Bound each (z, z') term
      have hterm :
          ∑ z : Z, ∑ z' : Z,
              (q z u * q z' u) *
                ((Finset.univ.filter (fun k : K => F k z = F k z')).card : ℝ) ≤
            (Fintype.card K : ℝ) * (∑ z : Z, (q z u) ^ 2) +
              (Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ * qu ^ 2 := by
        have hqu_sq : qu ^ 2 = ∑ z : Z, ∑ z' : Z, q z u * q z' u := by
          dsimp only [qu]; rw [sq, Finset.sum_mul_sum]
        rw [hqu_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Finset.mul_sum]
        have hdiag_split :
            ∑ z' : Z, (q z u * q z' u) *
                ((Finset.univ.filter (fun k : K => F k z = F k z')).card : ℝ) ≤
              (Fintype.card K : ℝ) * (q z u) ^ 2 +
                ∑ z' : Z, (Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ * (q z u * q z' u) := by
          have hsub :
              ∑ z' : Z, (q z u * q z' u) *
                  ((Finset.univ.filter (fun k : K => F k z = F k z')).card : ℝ) ≤
                ∑ z' : Z,
                  ((if z = z' then (Fintype.card K : ℝ) * (q z u) ^ 2 else 0) +
                    (Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ * (q z u * q z' u)) := by
            refine Finset.sum_le_sum fun z' _ => ?_
            have hqq : 0 ≤ q z u * q z' u := mul_nonneg (hq_nonneg z u) (hq_nonneg z' u)
            by_cases hzz : z = z'
            · subst hzz
              have hcard_eq : (Finset.univ.filter (fun k : K => F k z = F k z)).card =
                  Fintype.card K := by simp
              rw [hcard_eq, if_pos rfl, sq]
              have h2 : 0 ≤ (Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ * (q z u * q z u) := by
                positivity
              linarith
            · rw [if_neg hzz, zero_add]
              have h2u' := h2u z z' hzz
              have hle : ((Finset.univ.filter (fun k : K => F k z = F k z')).card : ℝ) ≤
                  (Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ := by
                rwa [div_le_iff₀ hK_pos, mul_comm] at h2u'
              calc (q z u * q z' u) *
                    ((Finset.univ.filter (fun k : K => F k z = F k z')).card : ℝ)
                  ≤ (q z u * q z' u) * ((Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹) :=
                    mul_le_mul_of_nonneg_left hle hqq
                _ = (Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ * (q z u * q z' u) := by ring
          calc ∑ z' : Z, (q z u * q z' u) *
                  ((Finset.univ.filter (fun k : K => F k z = F k z')).card : ℝ)
              ≤ ∑ z' : Z,
                  ((if z = z' then (Fintype.card K : ℝ) * (q z u) ^ 2 else 0) +
                    (Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ * (q z u * q z' u)) := hsub
            _ = (Fintype.card K : ℝ) * (q z u) ^ 2 +
                  ∑ z' : Z, (Fintype.card K : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ * (q z u * q z' u) := by
                rw [Finset.sum_add_distrib]
                simp
        exact hdiag_split
      linarith
    -- Now apply Cauchy-Schwarz on Fin (2^ℓ) × K
    have hdiff : ∀ (y : Fin (2 ^ ℓ)) (k : K),
        subdistHash q F y u k - subdistUnif (K := K) q y u k =
          (1 / (Fintype.card K : ℝ)) * (qH y k - ((2 : ℝ) ^ ℓ)⁻¹ * qu) := by
      intro y k
      unfold subdistHash subdistUnif
      dsimp only [qH, qu]
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 ^ ℓ) × K))
      (fun _ => (1 : ℝ))
      (fun p => |subdistHash q F p.1 u p.2 - subdistUnif (K := K) q p.1 u p.2|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq_sum :
        (∑ p : Fin (2 ^ ℓ) × K,
            (subdistHash q F p.1 u p.2 - subdistUnif (K := K) q p.1 u p.2) ^ 2) ≤
          (1 / (Fintype.card K : ℝ)) * ∑ z : Z, (q z u) ^ 2 := by
      rw [Fintype.sum_prod_type_right]
      simp_rw [hdiff, mul_pow, ← Finset.mul_sum]
      calc (1 / (Fintype.card K : ℝ)) ^ 2 *
            ∑ k : K, ∑ y : Fin (2 ^ ℓ), (qH y k - ((2 : ℝ) ^ ℓ)⁻¹ * qu) ^ 2
          ≤ (1 / (Fintype.card K : ℝ)) ^ 2 * ((Fintype.card K : ℝ) * ∑ z : Z, (q z u) ^ 2) :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = (1 / (Fintype.card K : ℝ)) * ∑ z : Z, (q z u) ^ 2 := by
            field_simp [ne_of_gt hK_pos]
    have hprod_le :
        (∑ y : Fin (2 ^ ℓ), ∑ k : K,
            |subdistHash q F y u k - subdistUnif (K := K) q y u k|) ^ 2 ≤
          (2 : ℝ) ^ ℓ * ∑ z : Z, (q z u) ^ 2 := by
      have h1 : (∑ y : Fin (2 ^ ℓ), ∑ k : K,
            |subdistHash q F y u k - subdistUnif (K := K) q y u k|) =
          ∑ p : Fin (2 ^ ℓ) × K,
            |subdistHash q F p.1 u p.2 - subdistUnif (K := K) q p.1 u p.2| := by
        rw [Fintype.sum_prod_type]
      rw [h1]
      calc (∑ p : Fin (2 ^ ℓ) × K,
              |subdistHash q F p.1 u p.2 - subdistUnif (K := K) q p.1 u p.2|) ^ 2
          ≤ ((2 ^ ℓ * Fintype.card K : ℕ) : ℝ) *
              ∑ p : Fin (2 ^ ℓ) × K,
                (subdistHash q F p.1 u p.2 - subdistUnif (K := K) q p.1 u p.2) ^ 2 := hcs
        _ ≤ ((2 ^ ℓ * Fintype.card K : ℕ) : ℝ) *
              ((1 / (Fintype.card K : ℝ)) * ∑ z : Z, (q z u) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_sum (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ ℓ * ∑ z : Z, (q z u) ^ 2 := by
            push_cast
            field_simp [ne_of_gt hK_pos]
    exact Real.le_sqrt_of_sq_le hprod_le
  -- Step 2: Sum over u and apply Cauchy-Schwarz with ∑_u q_u ≤ 1
  have hsum_reorder :
      (∑ y : Fin (2 ^ ℓ), ∑ u : U, ∑ k : K,
          |subdistHash q F y u k - subdistUnif (K := K) q y u k|) =
        ∑ u : U, ∑ y : Fin (2 ^ ℓ), ∑ k : K,
          |subdistHash q F y u k - subdistUnif (K := K) q y u k| := by
    rw [Finset.sum_comm]
  rw [hsum_reorder]
  have h_le_sqrt_sum :
      (∑ u : U, ∑ y : Fin (2 ^ ℓ), ∑ k : K,
          |subdistHash q F y u k - subdistUnif (K := K) q y u k|) ≤
        Real.sqrt ((2 : ℝ) ^ ℓ *
          ∑ u : U, Finset.univ.sup' Finset.univ_nonempty (fun z => q z u)) := by
    let qu : U → ℝ := fun u => ∑ z : Z, q z u
    let mu : U → ℝ := fun u => Finset.univ.sup' Finset.univ_nonempty (fun z => q z u)
    have hqu_nn : ∀ u, 0 ≤ qu u := fun u => Finset.sum_nonneg (fun z _ => hq_nonneg z u)
    have hmu_nn : ∀ u, 0 ≤ mu u := fun u => by
      obtain ⟨z₀⟩ := ‹Nonempty Z›
      exact le_trans (hq_nonneg z₀ u) (Finset.le_sup' (fun z => q z u) (Finset.mem_univ z₀))
    have hstep1 :
        (∑ u : U, ∑ y : Fin (2 ^ ℓ), ∑ k : K,
            |subdistHash q F y u k - subdistUnif (K := K) q y u k|) ≤
          ∑ u : U, Real.sqrt (qu u) * Real.sqrt ((2 : ℝ) ^ ℓ * mu u) := by
      refine Finset.sum_le_sum fun u _ => ?_
      refine le_trans (h_per_u u) ?_
      rw [← Real.sqrt_mul (hqu_nn u)]
      refine Real.sqrt_le_sqrt ?_
      have hsq_le : ∑ z : Z, (q z u) ^ 2 ≤ qu u * mu u := by
        dsimp only [qu, mu]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun z' => q z' u) (Finset.mem_univ z)) (hq_nonneg z u)
      calc (2 : ℝ) ^ ℓ * ∑ z : Z, (q z u) ^ 2
          ≤ (2 : ℝ) ^ ℓ * (qu u * mu u) := mul_le_mul_of_nonneg_left hsq_le (le_of_lt h2l_pos)
        _ = qu u * ((2 : ℝ) ^ ℓ * mu u) := by ring
    have hcs_u := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U)
      (fun u => Real.sqrt (qu u)) (fun u => Real.sqrt ((2 : ℝ) ^ ℓ * mu u))
    have hsq1 : ∑ u : U, (Real.sqrt (qu u)) ^ 2 = ∑ u : U, qu u :=
      Finset.sum_congr rfl fun u _ => Real.sq_sqrt (hqu_nn u)
    have hsq2 : ∑ u : U, (Real.sqrt ((2 : ℝ) ^ ℓ * mu u)) ^ 2 =
        (2 : ℝ) ^ ℓ * ∑ u : U, mu u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Real.sq_sqrt (mul_nonneg (le_of_lt h2l_pos) (hmu_nn u))
    have hqu_sum : ∑ u : U, qu u ≤ 1 := by
      dsimp only [qu]; rwa [Finset.sum_comm]
    rw [hsq1, hsq2] at hcs_u
    have hstep2 :
        (∑ u : U, Real.sqrt (qu u) * Real.sqrt ((2 : ℝ) ^ ℓ * mu u)) ≤
          Real.sqrt ((2 : ℝ) ^ ℓ * ∑ u : U, mu u) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (∑ u : U, Real.sqrt (qu u) * Real.sqrt ((2 : ℝ) ^ ℓ * mu u)) ^ 2
          ≤ (∑ u : U, qu u) * ((2 : ℝ) ^ ℓ * ∑ u : U, mu u) := hcs_u
        _ ≤ 1 * ((2 : ℝ) ^ ℓ * ∑ u : U, mu u) := by
            refine mul_le_mul_of_nonneg_right hqu_sum ?_
            exact mul_nonneg (le_of_lt h2l_pos) (Finset.sum_nonneg fun u _ => hmu_nn u)
        _ = (2 : ℝ) ^ ℓ * ∑ u : U, mu u := one_mul _
    exact le_trans hstep1 hstep2
  linarith

/-! ### Lemma 2: Continuity of Conditional Entropy -/

/-- Conditional distribution `P(· | V = v)` on `S` given `P.snd.pmf v > 0`. -/
noncomputable def condDistAt {S V : Type*} [Fintype S] [Fintype V]
    (P : ProbDist (S × V)) (v : V) (hv : 0 < P.snd.pmf v) : ProbDist S where
  pmf := fun s => P.pmf (s, v) / P.snd.pmf v
  nonneg := fun s => div_nonneg (P.nonneg (s, v)) (le_of_lt hv)
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hv)

/-- Conditional entropy equals the `P_V`-weighted average of `H(S | V = v)`. -/
lemma condEntropy_eq_weighted_avg {S V : Type*} [Fintype S] [Fintype V]
    (P : ProbDist (S × V)) :
    condEntropy P =
      ∑ v : V, if hv : 0 < P.snd.pmf v then
        P.snd.pmf v * shannonEntropy (condDistAt P v hv) else 0 := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : 0 < P.snd.pmf v
  · rw [dif_pos hv]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hsum_v : ∑ s : S, P.pmf (s, v) = P.snd.pmf v := rfl
    have hterm : ∀ s : S,
        P.snd.pmf v * negPLogP (P.pmf (s, v) / P.snd.pmf v) =
          negPLogP (P.pmf (s, v)) + P.pmf (s, v) * log2 (P.snd.pmf v) := by
      intro s
      by_cases hs : P.pmf (s, v) ≤ 0
      · have hs0 : P.pmf (s, v) = 0 := le_antisymm hs (P.nonneg (s, v))
        simp [hs0, negPLogP]
      · have hspos : 0 < P.pmf (s, v) := lt_of_not_ge hs
        have hdivpos : 0 < P.pmf (s, v) / P.snd.pmf v := div_pos hspos hv
        unfold negPLogP
        rw [if_neg (not_le.mpr hdivpos), if_neg (not_le.mpr hspos)]
        unfold log2
        rw [Real.log_div (ne_of_gt hspos) (ne_of_gt hv)]
        field_simp [ne_of_gt hv, hlog2]
        ring
    simp_rw [condDistAt, Finset.mul_sum, hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_v]
    unfold negPLogP
    rw [if_neg (not_le.mpr hv)]
    ring
  · rw [dif_neg hv]
    have hv0 : P.snd.pmf v = 0 := le_antisymm (not_lt.mp hv) (P.snd.nonneg v)
    have hall : ∀ s : S, P.pmf (s, v) = 0 := fun s =>
      le_antisymm
        (by
          have hle := Finset.single_le_sum (fun s' _ => P.nonneg (s', v)) (Finset.mem_univ s)
          change P.pmf (s, v) ≤ P.snd.pmf v at hle
          linarith)
        (P.nonneg (s, v))
    simp [hv0, hall, negPLogP]

/-- Total variation distance to `U_S ⊗ P_V` equals the `P_V`-weighted average of
    `TV(P_{S | V = v}, U_S)`. -/
lemma tvDistance_prod_uniform_eq_weighted_avg {S V : Type*} [Fintype S] [Fintype V] [Nonempty S]
    (P : ProbDist (S × V)) :
    tvDistance P (ProbDist.uniform.prod P.snd) =
      ∑ v : V, if hv : 0 < P.snd.pmf v then
        P.snd.pmf v * tvDistance (condDistAt P v hv) ProbDist.uniform else 0 := by
  unfold tvDistance
  rw [Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : 0 < P.snd.pmf v
  · rw [dif_pos hv]
    have hterm : ∀ s : S,
        |P.pmf (s, v) - (ProbDist.uniform.prod P.snd).pmf (s, v)| =
          P.snd.pmf v * |(condDistAt P v hv).pmf s - ProbDist.uniform.pmf s| := by
      intro s
      change |P.pmf (s, v) - ProbDist.uniform.pmf s * P.snd.pmf v| =
        P.snd.pmf v * |P.pmf (s, v) / P.snd.pmf v - ProbDist.uniform.pmf s|
      calc |P.pmf (s, v) - ProbDist.uniform.pmf s * P.snd.pmf v|
          = |P.snd.pmf v * (P.pmf (s, v) / P.snd.pmf v - ProbDist.uniform.pmf s)| := by
              congr 1; field_simp [ne_of_gt hv]
        _ = |P.snd.pmf v| * |P.pmf (s, v) / P.snd.pmf v - ProbDist.uniform.pmf s| := abs_mul _ _
        _ = P.snd.pmf v * |P.pmf (s, v) / P.snd.pmf v - ProbDist.uniform.pmf s| := by
              rw [abs_of_pos hv]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  · rw [dif_neg hv]
    have hv0 : P.snd.pmf v = 0 := le_antisymm (not_lt.mp hv) (P.snd.nonneg v)
    have hall : ∀ s : S, P.pmf (s, v) = 0 := fun s =>
      le_antisymm
        (by
          have hle := Finset.single_le_sum (fun s' _ => P.nonneg (s', v)) (Finset.mem_univ s)
          change P.pmf (s, v) ≤ P.snd.pmf v at hle
          linarith)
        (P.nonneg (s, v))
    have hzero : ∀ s : S, |P.pmf (s, v) - (ProbDist.uniform.prod P.snd).pmf (s, v)| = 0 := by
      intro s
      change |P.pmf (s, v) - ProbDist.uniform.pmf s * P.snd.pmf v| = 0
      rw [hall s, hv0]; simp
    simp [hzero]

/-- **Lemma 2 (`lem:ent-cont`, Continuity of Conditional Entropy)**:
    For any finite random variables `(S, V)` with `|S| = M ≥ 2` and
    `ε = TV(P_{S,V}, U_S ⊗ P_V)`,
    `I(S; V) ≤ log₂ M - H(S | V) ≤ ε log₂(M - 1) + h(ε)`. -/
theorem condEntropy_continuity_uniform {S V : Type*} [Fintype S] [Fintype V]
    (P : ProbDist (S × V)) (hcard : 2 ≤ Fintype.card S) :
    letI : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    let ε := tvDistance P (ProbDist.uniform.prod P.snd)
    mutualInfo P ≤ log2 (Fintype.card S : ℝ) - condEntropy P ∧
    log2 (Fintype.card S : ℝ) - condEntropy P ≤
      ε * log2 ((Fintype.card S : ℝ) - 1) + binaryEntropy ε := by
  letI : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  dsimp only
  constructor
  · have hle := shannonEntropy_le_log2_card P.fst
    unfold mutualInfo condEntropy
    linarith
  · set ε := tvDistance P (ProbDist.uniform.prod P.snd)
    let εv : V → ℝ := fun v =>
      if hv : 0 < P.snd.pmf v then tvDistance (condDistAt P v hv) ProbDist.uniform else 0
    have hε_eq : ε = ∑ v : V, P.snd.pmf v * εv v := by
      dsimp only [ε]
      rw [tvDistance_prod_uniform_eq_weighted_avg P]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [εv]
      by_cases hv : 0 < P.snd.pmf v
      · simp [hv]
      · simp [hv]
    have hεv_mem : ∀ v ∈ (Finset.univ : Finset V), εv v ∈ Set.Icc (0 : ℝ) 1 := by
      intro v _
      dsimp only [εv]
      by_cases hv : 0 < P.snd.pmf v
      · simp only [dif_pos hv]
        exact ⟨tvDistance_nonneg _ _, tvDistance_le_one _ _⟩
      · simp only [dif_neg hv]
        exact ⟨le_rfl, zero_le_one⟩
    have hjensen : ∑ v : V, P.snd.pmf v * binaryEntropy (εv v) ≤ binaryEntropy ε := by
      rw [hε_eq]
      simpa only [smul_eq_mul] using
        concaveOn_binaryEntropy.le_map_sum
          (fun v _ => P.snd.nonneg v) P.snd.sum_one hεv_mem
    have hpointwise : ∀ v : V,
        P.snd.pmf v * (log2 (Fintype.card S : ℝ) -
            (if hv : 0 < P.snd.pmf v then shannonEntropy (condDistAt P v hv) else 0)) ≤
          P.snd.pmf v * (εv v * log2 ((Fintype.card S : ℝ) - 1) + binaryEntropy (εv v)) := by
      intro v
      by_cases hv : 0 < P.snd.pmf v
      · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hv)
        simp only [dif_pos hv, εv]
        have haud := shannonEntropy_continuity_audenaert
          (ProbDist.uniform (α := S)) (condDistAt P v hv) hcard
        rw [Known.shannonEntropy_uniform, tvDistance_comm] at haud
        have h1 := (abs_le.mp haud).2
        have hlogb : Real.logb 2 ((Fintype.card S : ℝ) - 1) =
            log2 ((Fintype.card S : ℝ) - 1) := by
          unfold Real.logb log2; rfl
        rw [hlogb] at h1
        exact h1
      · have hv0 : P.snd.pmf v = 0 := le_antisymm (not_lt.mp hv) (P.snd.nonneg v)
        simp [hv0]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpointwise v)
    have hlhs :
        (∑ v : V, P.snd.pmf v * (log2 (Fintype.card S : ℝ) -
            (if hv : 0 < P.snd.pmf v then shannonEntropy (condDistAt P v hv) else 0))) =
          log2 (Fintype.card S : ℝ) - condEntropy P := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.snd.sum_one, one_mul]
      rw [condEntropy_eq_weighted_avg P]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : 0 < P.snd.pmf v
      · simp [hv]
      · simp [hv]
    have hrhs :
        (∑ v : V, P.snd.pmf v * (εv v * log2 ((Fintype.card S : ℝ) - 1) +
            binaryEntropy (εv v))) =
          ε * log2 ((Fintype.card S : ℝ) - 1) + ∑ v : V, P.snd.pmf v * binaryEntropy (εv v) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [hε_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    linarith

end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

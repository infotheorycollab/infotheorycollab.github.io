import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PhaseConverse

/-!
# Theorem 1 (Converse & Rational Reduction): Multi-Letter Capacity Region

Proves:
1. Dirichlet/Kronecker fractional-part approximation: for any `α ∈ (0, 1)` and `N, K ≥ 1`,
   there exists `m ≥ N` with `Int.fract (α * m) < 1 / K`.
2. Finite-blocklength multi-letter Fano bound: any length-`m` code with error `≤ ε` across
   all delays `e₁, e₂ ≤ d_m` induces empirical word laws `P₁, P₂` with
   `(1 - ε) * rateSum S (log2 M₁) (log2 M₂) - 1 ≤ shortMinJ_S W hd P₁ P₂ S`.
3. Converse of Theorem 1: `partAsyncMacCapacityRegion W α ⊆ multiLetterRegion W α hα0 hα1`.
4. Rational `α = a/b` restriction to multiples `k * b` (where `θ_m = 0`), ray formula (eq. (7)),
   and uniform lower semicomputability of `multiLetterRay` (computable non-decreasing sequence
   of rationals converging to `multiLetterRay`).
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Dirichlet / Kronecker Fractional-Part Approximation -/

/-- Step A: For any `α : ℝ` and `M ≥ 1`, there exists `m₀ ≥ 1` with `Int.fract (α * m₀) < 1 / M`. -/
lemma exists_pos_mul_fract_lt (α : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ Int.fract (α * (m₀ : ℝ)) < 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let bucket : Fin (M + 1) → Fin M := fun j =>
    ⟨Nat.floor ((M : ℝ) * Int.fract (α * (j.val : ℝ))), by
      have hf1 : Int.fract (α * (j.val : ℝ)) < 1 := Int.fract_lt_one _
      have hmul : (M : ℝ) * Int.fract (α * (j.val : ℝ)) < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hMpos.le (Int.fract_nonneg _))).mpr hmul⟩
  have hlt : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨j₁, j₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hlt
  -- WLOG j₁ < j₂
  wlog hlt_j : j₁.val < j₂.val generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm hbeq.symm (by omega)
  let d : ℕ := j₂.val - j₁.val
  have hd : 1 ≤ d := by omega
  have hdiff_lt : |Int.fract (α * (j₂.val : ℝ)) - Int.fract (α * (j₁.val : ℝ))| < 1 / (M : ℝ) := by
    have hfl : Nat.floor ((M : ℝ) * Int.fract (α * (j₁.val : ℝ))) =
        Nat.floor ((M : ℝ) * Int.fract (α * (j₂.val : ℝ))) := congrArg Fin.val hbeq
    have h1a : (Nat.floor ((M : ℝ) * Int.fract (α * (j₁.val : ℝ))) : ℝ) ≤
        (M : ℝ) * Int.fract (α * (j₁.val : ℝ)) := Nat.floor_le (mul_nonneg hMpos.le (Int.fract_nonneg _))
    have h1b : (M : ℝ) * Int.fract (α * (j₁.val : ℝ)) <
        (Nat.floor ((M : ℝ) * Int.fract (α * (j₁.val : ℝ))) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2a : (Nat.floor ((M : ℝ) * Int.fract (α * (j₂.val : ℝ))) : ℝ) ≤
        (M : ℝ) * Int.fract (α * (j₂.val : ℝ)) := Nat.floor_le (mul_nonneg hMpos.le (Int.fract_nonneg _))
    have h2b : (M : ℝ) * Int.fract (α * (j₂.val : ℝ)) <
        (Nat.floor ((M : ℝ) * Int.fract (α * (j₂.val : ℝ))) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfl] at h1a h1b
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hMpos]; nlinarith
    · rw [lt_div_iff₀ hMpos]; nlinarith
  have hd_cast : α * (d : ℝ) = α * (j₂.val : ℝ) - α * (j₁.val : ℝ) := by
    have : (d : ℝ) = (j₂.val : ℝ) - (j₁.val : ℝ) := Nat.cast_sub (by omega)
    rw [this]; ring
  by_cases hle : Int.fract (α * (j₁.val : ℝ)) ≤ Int.fract (α * (j₂.val : ℝ))
  · refine ⟨d, hd, ?_⟩
    have hsub : Int.fract (α * (j₂.val : ℝ)) - Int.fract (α * (j₁.val : ℝ)) < 1 / (M : ℝ) :=
      (abs_lt.mp hdiff_lt).2
    have hfr : Int.fract (α * (d : ℝ)) = Int.fract (α * (j₂.val : ℝ)) - Int.fract (α * (j₁.val : ℝ)) := by
      rw [hd_cast]
      have hdecomp : α * (j₂.val : ℝ) - α * (j₁.val : ℝ) =
          ((⌊α * (j₂.val : ℝ)⌋ - ⌊α * (j₁.val : ℝ)⌋ : ℤ) : ℝ) +
            (Int.fract (α * (j₂.val : ℝ)) - Int.fract (α * (j₁.val : ℝ))) := by
        simp only [Int.fract, Int.cast_sub]; ring
      rw [hdecomp, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [Int.fract_lt_one (α * (j₂.val : ℝ)), Int.fract_nonneg (α * (j₁.val : ℝ))]⟩
    linarith
  · push_neg at hle
    let δ : ℝ := Int.fract (α * (j₁.val : ℝ)) - Int.fract (α * (j₂.val : ℝ))
    have hδ_pos : 0 < δ := sub_pos.mpr hle
    have hδ_lt : δ < 1 / (M : ℝ) := by
      have := (abs_lt.mp hdiff_lt).1; dsimp only [δ]; linarith
    have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ_lt (by rw [div_le_one hMpos]; exact_mod_cast hM)
    let k : ℕ := Nat.floor (1 / δ)
    have hk_pos : 1 ≤ k := by
      have : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_lt1.le
      exact Nat.le_floor (by exact_mod_cast this)
    have hk_le : (k : ℝ) * δ ≤ 1 := by
      have := Nat.floor_le (div_nonneg zero_le_one hδ_pos.le)
      exact (le_div_iff₀ hδ_pos).mp this
    have hk_gt : 1 < ((k : ℝ) + 1) * δ := by
      have := Nat.lt_floor_add_one (1 / δ)
      exact (div_lt_iff₀ hδ_pos).mp this
    refine ⟨k * d, Nat.mul_pos hk_pos hd, ?_⟩
    have hfr_d : α * (d : ℝ) = ((⌊α * (j₂.val : ℝ)⌋ - ⌊α * (j₁.val : ℝ)⌋ : ℤ) : ℝ) - δ := by
      rw [hd_cast]; dsimp only [δ]; simp only [Int.fract, Int.cast_sub]; ring
    have hdecomp : α * ((k * d : ℕ) : ℝ) =
        (((k : ℤ) * (⌊α * (j₂.val : ℝ)⌋ - ⌊α * (j₁.val : ℝ)⌋) - 1 : ℤ) : ℝ) + (1 - (k : ℝ) * δ) := by
      rw [Nat.cast_mul, ← mul_assoc, mul_comm α (k : ℝ), mul_assoc, hfr_d]
      push_cast; ring
    have hfr_kd : Int.fract (α * ((k * d : ℕ) : ℝ)) = 1 - (k : ℝ) * δ := by
      rw [hdecomp, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [mul_pos (Nat.cast_pos.mpr hk_pos) hδ_pos]⟩
    rw [hfr_kd]
    linarith

/-- Step B: For any `α : ℝ` and `N, K ≥ 1`, there exists `m ≥ N` with `Int.fract (α * m) < 1 / K`. -/
theorem exists_large_mul_fract_lt (α : ℝ) {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    ∃ m : ℕ, N ≤ m ∧ Int.fract (α * (m : ℝ)) < 1 / (K : ℝ) := by
  obtain ⟨m₀, hm₀, hfr⟩ := exists_pos_mul_fract_lt α (M := K * N) (Nat.mul_pos hK hN)
  refine ⟨N * m₀, Nat.le_mul_of_pos_right N hm₀, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_lt : (N : ℝ) * Int.fract (α * (m₀ : ℝ)) < 1 / (K : ℝ) := by
    rw [Nat.cast_mul] at hfr
    have h1 : (N : ℝ) * Int.fract (α * (m₀ : ℝ)) < (N : ℝ) * (1 / ((K : ℝ) * (N : ℝ))) :=
      mul_lt_mul_of_pos_left hfr hNpos
    have h2 : (N : ℝ) * (1 / ((K : ℝ) * (N : ℝ))) = 1 / (K : ℝ) := by
      field_simp [hNpos.ne', hKpos.ne']
    linarith
  have hlt1 : (N : ℝ) * Int.fract (α * (m₀ : ℝ)) < 1 :=
    lt_of_lt_of_le hmul_lt (by rw [div_le_one hKpos]; exact_mod_cast hK)
  have hdecomp : α * ((N * m₀ : ℕ) : ℝ) =
      (((N : ℤ) * ⌊α * (m₀ : ℝ)⌋ : ℤ) : ℝ) + (N : ℝ) * Int.fract (α * (m₀ : ℝ)) := by
    calc α * ((N * m₀ : ℕ) : ℝ)
        = (N : ℝ) * (α * (m₀ : ℝ)) := by push_cast; ring
      _ = (N : ℝ) * ((⌊α * (m₀ : ℝ)⌋ : ℝ) + Int.fract (α * (m₀ : ℝ))) := by rw [Int.floor_add_fract]
      _ = (((N : ℤ) * ⌊α * (m₀ : ℝ)⌋ : ℤ) : ℝ) + (N : ℝ) * Int.fract (α * (m₀ : ℝ)) := by push_cast; ring
  rw [hdecomp, Int.fract_intCast_add,
    Int.fract_eq_self.mpr ⟨mul_nonneg hNpos.le (Int.fract_nonneg _), hlt1⟩]
  exact hmul_lt

/-! ### Finite-Blocklength Multi-Letter Fano Bound -/

/-- Effective DMC from current word pair `(u₁, u₂)` to output `Z_e` averaging over the four
    independent neighboring words `(U₁p, U₁n) ~ P₁²` and `(U₂p, U₂n) ~ P₂²`. -/
noncomputable def shortBlockEffDMC {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    DMC ((Fin m → X₁) × (Fin m → X₂)) (Fin (m + d_m) → Y) where
  trans := fun u z =>
    ∑ u₁p : Fin m → X₁, ∑ u₁n : Fin m → X₁, ∑ u₂p : Fin m → X₂, ∑ u₂n : Fin m → X₂,
      P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
        (W.power (m + d_m)).trans
          (fun j => (shortShiftedSym hd u₁p u.1 u₁n e₁ he₁ j,
                     shortShiftedSym hd u₂p u.2 u₂n e₂ he₂ j)) z
  nonneg := fun u z =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (P₁.nonneg _) (P₁.nonneg _))
          (P₂.nonneg _)) (P₂.nonneg _)) ((W.power (m + d_m)).nonneg _ z)
  sum_one := fun u => by
    have hcomm4 : ∀ (f : (Fin m → X₁) → (Fin m → X₁) → (Fin m → X₂) → (Fin m → X₂) → (Fin (m + d_m) → Y) → ℝ),
        (∑ z, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d z) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ z, f a b c d z := by
      intro f
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm4]
    have hstep : ∀ u₁p u₁n u₂p u₂n,
        (∑ z : Fin (m + d_m) → Y, P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
          (W.power (m + d_m)).trans
            (fun j => (shortShiftedSym hd u₁p u.1 u₁n e₁ he₁ j,
                       shortShiftedSym hd u₂p u.2 u₂n e₂ he₂ j)) z) =
        P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n := fun u₁p u₁n u₂p u₂n => by
      rw [← Finset.mul_sum, (W.power (m + d_m)).sum_one, mul_one]
    simp_rw [hstep]
    simp_rw [← Finset.mul_sum, P₂.sum_one, mul_one]
    simp_rw [← Finset.mul_sum, P₂.sum_one, mul_one]
    simp_rw [← Finset.mul_sum, P₁.sum_one, mul_one]
    exact P₁.sum_one

/-- `shortBlockJoint` equals the joint distribution of `shortBlockEffDMC` under `P₁ × P₂`
    (up to tuple reassociation). -/
lemma shortBlockJoint_eq_effDMC {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    (shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => ((t.1, t.2.1), t.2.2)) =
      (shortBlockEffDMC W hd P₁ P₂ e₁ e₂ he₁ he₂).joint (P₁.prod P₂) := by
  classical
  unfold shortBlockJoint shortBlockFullJoint shortBlockEffDMC DMC.joint ProbDist.prod tripleProd
  rw [map_comp_eq]
  unfold ProbDist.map
  congr; funext ⟨⟨u₁c, u₂c⟩, z⟩; dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Collapse the sums over `u₁c', u₂c', z'` to singletons
  have hcollapse :
      (∑ u₁p : Fin m → X₁, ∑ u₁c' : Fin m → X₁, ∑ u₁n : Fin m → X₁,
        ∑ u₂p : Fin m → X₂, ∑ u₂c' : Fin m → X₂, ∑ u₂n : Fin m → X₂,
        ∑ z' : Fin (m + d_m) → Y,
          if ((u₁c', u₂c'), z') = ((u₁c, u₂c), z) then
            P₁.pmf u₁p * (P₁.pmf u₁c' * P₁.pmf u₁n) * (P₂.pmf u₂p * (P₂.pmf u₂c' * P₂.pmf u₂n)) *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd u₁p u₁c' u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p u₂c' u₂n e₂ he₂ j)) z'
          else 0) =
      P₁.pmf u₁c * P₂.pmf u₂c *
        ∑ u₁p : Fin m → X₁, ∑ u₁n : Fin m → X₁, ∑ u₂p : Fin m → X₂, ∑ u₂n : Fin m → X₂,
          P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
            (W.power (m + d_m)).trans
              (fun j => (shortShiftedSym hd u₁p u₁c u₁n e₁ he₁ j,
                         shortShiftedSym hd u₂p u₂c u₂n e₂ he₂ j)) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁p _ => ?_
    rw [Finset.sum_eq_single u₁c]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂p _ => ?_
      rw [Finset.sum_eq_single u₂c]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂n _ => ?_
        rw [Finset.sum_eq_single z]
        · simp only [↓reduceIte]; ring
        · intro z' _ hz'; simp [hz']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u₂c' _ hu₂; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hu₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u₁c' _ hu₁
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hu₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hcollapse

private lemma sum_map_mul {A B : Type*} [Fintype A] [Fintype B]
    (Q : ProbDist A) (f : A → B) (g : B → ℝ) :
    ∑ b : B, (Q.map f).pmf b * g b = ∑ a : A, Q.pmf a * g (f a) := by
  classical
  unfold ProbDist.map; dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite-blocklength multi-letter Fano converse: any length-`m` code `(enc₁, enc₂, dec)` with
    error `≤ ε` at delay `(e₁, e₂) ≤ d_m` gives `(1 - ε) * rateSum S (log2 M₁) (log2 M₂) - 1 ≤ J_S(e)`
    for the empirical input laws `P₁ = U₁.map enc₁`, `P₂ = U₂.map enc₂`. -/
theorem multiletter_fano_bound {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m M₁ M₂ : ℕ} (hd : d_m < m) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → Fin m → X₁) (enc₂ : Fin M₂ → Fin m → X₂)
    (dec : (Fin (m + d_m) → Y) → Fin M₁ × Fin M₂)
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) (S : SubsetId) :
    letI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
    letI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
    let P₁ := (ProbDist.uniform (α := Fin M₁)).map enc₁
    let P₂ := (ProbDist.uniform (α := Fin M₂)).map enc₂
    let pe := asyncMacBlockError W hd enc₁ enc₂ dec e₁ e₂ he₁ he₂
    (1 - pe) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
      shortJ_S W hd P₁ P₂ S e₁ e₂ he₁ he₂ := by
  classical
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  let U₁ := ProbDist.uniform (α := Fin M₁)
  let U₂ := ProbDist.uniform (α := Fin M₂)
  let P₁ := U₁.map enc₁
  let P₂ := U₂.map enc₂
  let Weff := shortBlockEffDMC W hd P₁ P₂ e₁ e₂ he₁ he₂
  let encPair : Fin M₁ × Fin M₂ → (Fin m → X₁) × (Fin m → X₂) := fun m => (enc₁ m.1, enc₂ m.2)
  let P_MZ : ProbDist ((Fin M₁ × Fin M₂) × (Fin (m + d_m) → Y)) :=
    (dmcPre Weff encPair).joint (U₁.prod U₂)
  -- Verify `estErrorProb P_MZ dec = asyncMacBlockError W hd enc₁ enc₂ dec e₁ e₂ he₁ he₂`
  have hpe_eq : estErrorProb P_MZ dec = asyncMacBlockError W hd enc₁ enc₂ dec e₁ e₂ he₁ he₂ := by
    unfold estErrorProb P_MZ dmcPre Weff shortBlockEffDMC DMC.joint ProbDist.prod asyncMacBlockError
    have hne : ¬ (M₁ = 0 ∨ M₂ = 0) := by omega
    simp only [hne, ↓reduceIte]
    -- Expand P₁.pmf and P₂.pmf via sums over `Fin M₁, Fin M₂`
    have hexp : ∀ (m₁c : Fin M₁) (m₂c : Fin M₂) (z : Fin (m + d_m) → Y),
        (U₁.pmf m₁c * U₂.pmf m₂c) *
          (∑ u₁p, ∑ u₁n, ∑ u₂p, ∑ u₂n,
            P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd u₁p (enc₁ m₁c) u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z) =
        ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
          ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂,
            (W.power (m + d_m)).trans
              (fun j => (shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ j,
                         shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ j)) z := by
      intro m₁c m₂c z
      have hs1 : (∑ u₁p, ∑ u₁n, ∑ u₂p, ∑ u₂n,
            P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd u₁p (enc₁ m₁c) u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z) =
          ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂,
            U₁.pmf m₁p * U₁.pmf m₁n * U₂.pmf m₂p * U₂.pmf m₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) (enc₁ m₁n) e₁ he₁ j,
                           shortShiftedSym hd (enc₂ m₂p) (enc₂ m₂c) (enc₂ m₂n) e₂ he₂ j)) z := by
        have hstep1 := sum_map_mul U₁ enc₁ (fun u₁p : Fin m → X₁ => ∑ u₁n, ∑ u₂p, ∑ u₂n,
            P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd u₁p (enc₁ m₁c) u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z)
        have hrew1 : (∑ u₁p, ∑ u₁n, ∑ u₂p, ∑ u₂n,
            P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd u₁p (enc₁ m₁c) u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z) =
            ∑ u₁p, P₁.pmf u₁p * ∑ u₁n, ∑ u₂p, ∑ u₂n,
            P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd u₁p (enc₁ m₁c) u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z := by
          refine Finset.sum_congr rfl fun u₁p _ => ?_
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew1, hstep1]
        refine Finset.sum_congr rfl fun m₁p _ => ?_
        have hstep2 := sum_map_mul U₁ enc₁ (fun u₁n : Fin m → X₁ => ∑ u₂p, ∑ u₂n,
            P₂.pmf u₂p * P₂.pmf u₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z)
        have hrew2 : (∑ u₁n, ∑ u₂p, ∑ u₂n,
            P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z) =
            ∑ u₁n, P₁.pmf u₁n * ∑ u₂p, ∑ u₂n,
            P₂.pmf u₂p * P₂.pmf u₂n *
              (W.power (m + d_m)).trans
                (fun j => (shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) u₁n e₁ he₁ j,
                           shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z := by
          refine Finset.sum_congr rfl fun u₁n _ => ?_
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew2, hstep2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁n _ => ?_
        have hstep3 := sum_map_mul U₂ enc₂ (fun u₂p : Fin m → X₂ => ∑ u₂n, P₂.pmf u₂n *
            (W.power (m + d_m)).trans
              (fun j => (shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) (enc₁ m₁n) e₁ he₁ j,
                         shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z)
        have hrew3 : (∑ u₂p, ∑ u₂n, P₂.pmf u₂p * P₂.pmf u₂n *
            (W.power (m + d_m)).trans
              (fun j => (shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) (enc₁ m₁n) e₁ he₁ j,
                         shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z) =
            ∑ u₂p, P₂.pmf u₂p * ∑ u₂n, P₂.pmf u₂n *
            (W.power (m + d_m)).trans
              (fun j => (shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) (enc₁ m₁n) e₁ he₁ j,
                         shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z := by
          refine Finset.sum_congr rfl fun u₂p _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew3, hstep3, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂p _ => ?_
        have hstep4 := sum_map_mul U₂ enc₂ (fun u₂n : Fin m → X₂ =>
            (W.power (m + d_m)).trans
              (fun j => (shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) (enc₁ m₁n) e₁ he₁ j,
                         shortShiftedSym hd (enc₂ m₂p) (enc₂ m₂c) u₂n e₂ he₂ j)) z)
        rw [hstep4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂n _ => by ring
      rw [hs1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁n _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂n _ => ?_
      have hsh1 : shortShiftedSym hd (enc₁ m₁p) (enc₁ m₁c) (enc₁ m₁n) e₁ he₁ =
          shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ := by
        funext j; unfold shortShiftedSym shiftedSym; split_ifs <;> rfl
      have hsh2 : shortShiftedSym hd (enc₂ m₂p) (enc₂ m₂c) (enc₂ m₂n) e₂ he₂ =
          shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ := by
        funext j; unfold shortShiftedSym shiftedSym; split_ifs <;> rfl
      rw [hsh1, hsh2]
      simp only [U₁, U₂, ProbDist.uniform, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp only [encPair]
    -- Match the sums by moving `m₁p` outside `m₁c` and `z` inside
    have hlhs : (∑ m₁c : Fin M₁, ∑ m₂c : Fin M₂, ∑ z : Fin (m + d_m) → Y,
        if dec z ≠ (m₁c, m₂c) then
          (U₁.pmf m₁c * U₂.pmf m₂c) *
            (∑ u₁p, ∑ u₁n, ∑ u₂p, ∑ u₂n,
              P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
                (W.power (m + d_m)).trans
                  (fun j => (shortShiftedSym hd u₁p (enc₁ m₁c) u₁n e₁ he₁ j,
                             shortShiftedSym hd u₂p (enc₂ m₂c) u₂n e₂ he₂ j)) z)
        else 0) =
      ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
          ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
            ∑ z : Fin (m + d_m) → Y,
              if dec z ≠ (m₁c, m₂c) then
                (W.power (m + d_m)).trans
                  (fun j => (shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ j,
                             shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ j)) z
              else 0 := by
      simp_rw [hexp]
      -- Pull the constant out and push `if dec z ≠ (m₁c, m₂c)` inside the neighbor sums
      have hite : ∀ m₁c m₂c z,
          (if dec z ≠ (m₁c, m₂c) then
            ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
              ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂,
                (W.power (m + d_m)).trans
                  (fun j => (shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ j,
                             shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ j)) z
          else 0) =
          ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
            ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂,
              if dec z ≠ (m₁c, m₂c) then
                (W.power (m + d_m)).trans
                  (fun j => (shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ j,
                             shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ j)) z
              else 0 := fun m₁c m₂c z => by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.mul_sum]
      congr 1
      -- Swap `z` inside the 4 neighbor sums, then swap `m₁p` and `m₂c` to match RHS
      have hz_in : ∀ m₁c m₂c,
          (∑ z : Fin (m + d_m) → Y, ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂,
            if dec z ≠ (m₁c, m₂c) then
              (W.power (m + d_m)).trans
                (fun j => (shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ j,
                           shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ j)) z
            else 0) =
          ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂, ∑ z : Fin (m + d_m) → Y,
            if dec z ≠ (m₁c, m₂c) then
              (W.power (m + d_m)).trans
                (fun j => (shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ j,
                           shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ j)) z
            else 0 := fun m₁c m₂c => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hz_in]
      -- Now reorder `m₁c, m₂c, m₁p, m₁n, m₂p, m₂n` → `m₁p, m₁c, m₁n, m₂p, m₂c, m₂n`
      have hmove : ∀ m₁c,
          (∑ m₂c : Fin M₂, ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂,
            ∑ z : Fin (m + d_m) → Y,
              if dec z ≠ (m₁c, m₂c) then
                (W.power (m + d_m)).trans
                  (fun j => (shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ j,
                             shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ j)) z
              else 0) =
          ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
            ∑ z : Fin (m + d_m) → Y,
              if dec z ≠ (m₁c, m₂c) then
                (W.power (m + d_m)).trans
                  (fun j => (shiftedSym hd enc₁ m₁p m₁c m₁n e₁ he₁ j,
                             shiftedSym hd enc₂ m₂p m₂c m₂n e₂ he₂ j)) z
              else 0 := fun m₁c => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hmove]
      exact Finset.sum_comm
    exact hlhs
  -- Now apply Fano's inequality for each `S : SubsetId`!
  cases S with
  | s12 =>
    have hf := fano_inequality_card P_MZ dec
    have hbin : binaryEntropy (estErrorProb P_MZ dec) ≤ 1 :=
      InfoTheory.Known.binaryEntropy_le_one (estErrorProb_nonneg P_MZ dec) (estErrorProb_le_one P_MZ dec)
    have hHM : shannonEntropy P_MZ.fst = log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
      change shannonEntropy ((dmcPre Weff encPair).joint (U₁.prod U₂)).fst = _
      rw [dmc_joint_fst, shannonEntropy_prod]
      have h1 : shannonEntropy U₁ = log2 (M₁ : ℝ) := by
        simpa [Fintype.card_fin] using (shannonEntropy_eq_log2_card_iff U₁).mpr rfl
      have h2 : shannonEntropy U₂ = log2 (M₂ : ℝ) := by
        simpa [Fintype.card_fin] using (shannonEntropy_eq_log2_card_iff U₂).mpr rfl
      rw [h1, h2]
    have hmi_eq : mutualInfo P_MZ = shortJ_S W hd P₁ P₂ .s12 e₁ e₂ he₁ he₂ := by
      dsimp only [P_MZ, shortJ_S]
      rw [dmcPre_mutualInfo_eq, probDist_prod_map_prod, ← shortBlockJoint_eq_effDMC]
    have hcard : log2 (Fintype.card (Fin M₁ × Fin M₂) : ℝ) = log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact log2_mul_pos (Nat.cast_pos.mpr hM₁) (Nat.cast_pos.mpr hM₂)
    unfold condEntropy at hf
    unfold mutualInfo at hmi_eq
    dsimp only [rateSum]
    rw [hHM] at hmi_eq
    rw [hcard, hpe_eq] at hf
    rw [hpe_eq] at hbin
    linarith
  | s1 =>
    -- Apply Fano to `R₁ := P_MZ.map (fun t => (t.1.1, (t.2, t.1.2)))` with `g₁ (z, m₂) := (dec z).1`
    let R₁ : ProbDist (Fin M₁ × ((Fin (m + d_m) → Y) × Fin M₂)) :=
      P_MZ.map (fun t => (t.1.1, (t.2, t.1.2)))
    let g₁ : (Fin (m + d_m) → Y) × Fin M₂ → Fin M₁ := fun zm => (dec zm.1).1
    have hf := fano_inequality_card R₁ g₁
    have hbin : binaryEntropy (estErrorProb R₁ g₁) ≤ 1 :=
      InfoTheory.Known.binaryEntropy_le_one (estErrorProb_nonneg R₁ g₁) (estErrorProb_le_one R₁ g₁)
    have herr_le : estErrorProb R₁ g₁ ≤ estErrorProb P_MZ dec := by
      have hpmf : ∀ m₁ z m₂, R₁.pmf (m₁, (z, m₂)) = P_MZ.pmf ((m₁, m₂), z) := fun m₁ z m₂ => by
        unfold R₁ ProbDist.map; dsimp only
        rw [Finset.sum_eq_single ((m₁, m₂), z)]
        · simp
        · intro t _ hne; split_ifs with h
          · exfalso; apply hne
            rcases t with ⟨⟨a, b⟩, c⟩; simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold estErrorProb
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [hpmf]
      refine Finset.sum_le_sum fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun m₂ _ => Finset.sum_le_sum fun z _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h1; dsimp only [g₁]; rw [not_not.mp h2]
      · exact P_MZ.nonneg _
      · exact le_rfl
    have hR₁_fst : R₁.fst = U₁ := by
      rw [← probDist_map_fst, map_comp_eq]
      change P_MZ.map (Prod.fst ∘ Prod.fst) = U₁
      rw [← map_comp_eq, probDist_map_fst, probDist_map_fst, dmc_joint_fst, probDist_prod_fst]
    have hHR₁ : shannonEntropy R₁.fst = log2 (M₁ : ℝ) := by
      rw [hR₁_fst]; simpa [Fintype.card_fin] using (shannonEntropy_eq_log2_card_iff U₁).mpr rfl
    -- `mutualInfo R₁ = shortJ_S W hd P₁ P₂ .s1 e₁ e₂ he₁ he₂` via `mixDist`!
    let Wslice (u₂ : Fin m → X₂) : DMC (Fin m → X₁) (Fin (m + d_m) → Y) :=
      { trans := fun u₁ z => Weff.trans (u₁, u₂) z
        nonneg := fun u₁ z => Weff.nonneg (u₁, u₂) z
        sum_one := fun u₁ => Weff.sum_one (u₁, u₂) }
    have hmi_eq : mutualInfo R₁ = shortJ_S W hd P₁ P₂ .s1 e₁ e₂ he₁ he₂ := by
      let mix1 := mixDist U₂ (fun m₂ => (dmcPre (Wslice (enc₂ m₂)) enc₁).joint U₁)
      have hmix1 : P_MZ.map (fun t => (t.1.1, t.2, t.1.2)) = mix1 := by
        unfold ProbDist.map mix1 mixDist dmcPre Wslice P_MZ DMC.joint ProbDist.prod encPair
        congr; funext ⟨m₁, z, m₂⟩; dsimp only
        rw [Finset.sum_eq_single ((m₁, m₂), z)]
        · simp only [↓reduceIte, dmcPre]; ring
        · intro t _ hne; split_ifs with h
          · exfalso; apply hne
            rcases t with ⟨⟨a, b⟩, c⟩; simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmi_R1 : mutualInfo R₁ = condMutualInfo mix1 := by
        unfold mutualInfo condMutualInfo; dsimp only
        have h1 : shannonEntropy R₁ = shannonEntropy mix1 := by
          rw [← hmix1]
        have h2 : R₁.snd = mix1.map (fun t => (t.2.1, t.2.2)) := by
          rw [← hmix1, ← probDist_map_snd]
        have h3 : mix1.map (fun t => (t.1, t.2.2)) = U₁.prod U₂ := by
          rw [← hmix1, map_comp_eq]
          change P_MZ.map Prod.fst = U₁.prod U₂
          rw [probDist_map_fst, dmc_joint_fst]
        have h4 : mix1.map (fun t => t.2.2) = U₂ := by
          rw [← hmix1, map_comp_eq]
          change P_MZ.map (Prod.snd ∘ Prod.fst) = U₂
          rw [← map_comp_eq, probDist_map_snd, probDist_map_fst, dmc_joint_fst, probDist_prod_snd]
        rw [hR₁_fst, h1, h2, h3, h4, shannonEntropy_prod]; ring
      rw [hmi_R1, condMutualInfo_mixDist]
      simp_rw [dmcPre_mutualInfo_eq]
      -- Push sum over `m₂ : Fin M₂` to `u₂ : Fin m → X₂` with `P₂ = U₂.map enc₂`
      have hpush : ∑ m₂ : Fin M₂, U₂.pmf m₂ * mutualInfo ((Wslice (enc₂ m₂)).joint P₁) =
          ∑ u₂ : Fin m → X₂, P₂.pmf u₂ * mutualInfo ((Wslice u₂).joint P₁) := by
        unfold P₂ ProbDist.map; dsimp only
        symm
        trans (∑ u₂ : Fin m → X₂, ∑ m₂ : Fin M₂,
            if enc₂ m₂ = u₂ then U₂.pmf m₂ * mutualInfo ((Wslice u₂).joint P₁) else 0)
        · refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [Finset.sum_eq_single (enc₂ m₂)]
          · simp
          · intro u₂ _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpush, ← condMutualInfo_mixDist P₂ (fun u₂ => (Wslice u₂).joint P₁)]
      dsimp only [shortJ_S]
      congr 1
      have hJ := shortBlockJoint_eq_effDMC W hd P₁ P₂ e₁ e₂ he₁ he₂
      have hre : (shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => (t.1, t.2.2, t.2.1)) =
          ((shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => ((t.1, t.2.1), t.2.2))).map
            (fun t => (t.1.1, t.2, t.1.2)) := by
        rw [map_comp_eq]; rfl
      rw [hre, hJ]
      unfold ProbDist.map DMC.joint ProbDist.prod mixDist Wslice
      congr; funext ⟨u₁, z, u₂⟩; dsimp only
      rw [Finset.sum_eq_single ((u₁, u₂), z)]
      · simp only [↓reduceIte]; ring
      · intro t _ hne; split_ifs with h
        · exfalso; apply hne
          rcases t with ⟨⟨a, b⟩, c⟩; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlog1 : 0 ≤ log2 (M₁ : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁)) (Real.log_pos (by norm_num)).le
    unfold condEntropy at hf
    unfold mutualInfo at hmi_eq
    dsimp only [rateSum]
    rw [hHR₁] at hmi_eq
    rw [Fintype.card_fin] at hf
    rw [hpe_eq] at herr_le
    nlinarith
  | s2 =>
    -- Symmetric to `s1`
    let R₂ : ProbDist (Fin M₂ × ((Fin (m + d_m) → Y) × Fin M₁)) :=
      P_MZ.map (fun t => (t.1.2, (t.2, t.1.1)))
    let g₂ : (Fin (m + d_m) → Y) × Fin M₁ → Fin M₂ := fun zm => (dec zm.1).2
    have hf := fano_inequality_card R₂ g₂
    have hbin : binaryEntropy (estErrorProb R₂ g₂) ≤ 1 :=
      InfoTheory.Known.binaryEntropy_le_one (estErrorProb_nonneg R₂ g₂) (estErrorProb_le_one R₂ g₂)
    have herr_le : estErrorProb R₂ g₂ ≤ estErrorProb P_MZ dec := by
      have hpmf : ∀ m₂ z m₁, R₂.pmf (m₂, (z, m₁)) = P_MZ.pmf ((m₁, m₂), z) := fun m₂ z m₁ => by
        unfold R₂ ProbDist.map; dsimp only
        rw [Finset.sum_eq_single ((m₁, m₂), z)]
        · simp
        · intro t _ hne; split_ifs with h
          · exfalso; apply hne
            rcases t with ⟨⟨a, b⟩, c⟩; simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold estErrorProb
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [hpmf]
      have hswap : (∑ m₂ : Fin M₂, ∑ z : Fin (m + d_m) → Y, ∑ m₁ : Fin M₁,
          if g₂ (z, m₁) ≠ m₂ then P_MZ.pmf ((m₁, m₂), z) else 0) =
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ z : Fin (m + d_m) → Y,
          if g₂ (z, m₁) ≠ m₂ then P_MZ.pmf ((m₁, m₂), z) else 0 := by
        have h1 : ∀ m₂, (∑ z, ∑ m₁, if g₂ (z, m₁) ≠ m₂ then P_MZ.pmf ((m₁, m₂), z) else 0) =
            ∑ m₁, ∑ z, if g₂ (z, m₁) ≠ m₂ then P_MZ.pmf ((m₁, m₂), z) else 0 := fun _ => Finset.sum_comm
        simp_rw [h1]; exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ =>
        Finset.sum_le_sum fun z _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h1; dsimp only [g₂]; rw [not_not.mp h2]
      · exact P_MZ.nonneg _
      · exact le_rfl
    have hR₂_fst : R₂.fst = U₂ := by
      rw [← probDist_map_fst, map_comp_eq]
      change P_MZ.map (Prod.snd ∘ Prod.fst) = U₂
      rw [← map_comp_eq, probDist_map_snd, probDist_map_fst, dmc_joint_fst, probDist_prod_snd]
    have hHR₂ : shannonEntropy R₂.fst = log2 (M₂ : ℝ) := by
      rw [hR₂_fst]; simpa [Fintype.card_fin] using (shannonEntropy_eq_log2_card_iff U₂).mpr rfl
    let Wslice (u₁ : Fin m → X₁) : DMC (Fin m → X₂) (Fin (m + d_m) → Y) :=
      { trans := fun u₂ z => Weff.trans (u₁, u₂) z
        nonneg := fun u₂ z => Weff.nonneg (u₁, u₂) z
        sum_one := fun u₂ => Weff.sum_one (u₁, u₂) }
    have hmi_eq : mutualInfo R₂ = shortJ_S W hd P₁ P₂ .s2 e₁ e₂ he₁ he₂ := by
      let mix2 := mixDist U₁ (fun m₁ => (dmcPre (Wslice (enc₁ m₁)) enc₂).joint U₂)
      have hmix2 : P_MZ.map (fun t => (t.1.2, t.2, t.1.1)) = mix2 := by
        unfold ProbDist.map mix2 mixDist dmcPre Wslice P_MZ DMC.joint ProbDist.prod encPair
        congr; funext ⟨m₂, z, m₁⟩; dsimp only
        rw [Finset.sum_eq_single ((m₁, m₂), z)]
        · simp only [↓reduceIte, dmcPre]; ring
        · intro t _ hne; split_ifs with h
          · exfalso; apply hne
            rcases t with ⟨⟨a, b⟩, c⟩; simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmi_R2 : mutualInfo R₂ = condMutualInfo mix2 := by
        unfold mutualInfo condMutualInfo; dsimp only
        have h1 : shannonEntropy R₂ = shannonEntropy mix2 := by
          rw [← hmix2]
        have h2 : R₂.snd = mix2.map (fun t => (t.2.1, t.2.2)) := by
          rw [← hmix2, ← probDist_map_snd]
        have h3 : mix2.map (fun t => (t.1, t.2.2)) = U₂.prod U₁ := by
          rw [← hmix2, map_comp_eq]
          change P_MZ.map (Prod.swap ∘ Prod.fst) = U₂.prod U₁
          rw [← map_comp_eq, probDist_map_fst, dmc_joint_fst]
          unfold ProbDist.map ProbDist.prod
          congr; funext ⟨m₂, m₁⟩; dsimp only
          rw [Finset.sum_eq_single (m₁, m₂)]
          · simp [mul_comm]
          · intro t _ hne; split_ifs with h
            · exfalso; apply hne; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        have h4 : mix2.map (fun t => t.2.2) = U₁ := by
          rw [← hmix2, map_comp_eq]
          change P_MZ.map (Prod.fst ∘ Prod.fst) = U₁
          rw [← map_comp_eq, probDist_map_fst, probDist_map_fst, dmc_joint_fst, probDist_prod_fst]
        rw [hR₂_fst, h1, h2, h3, h4, shannonEntropy_prod]; ring
      rw [hmi_R2, condMutualInfo_mixDist]
      simp_rw [dmcPre_mutualInfo_eq]
      have hpush : ∑ m₁ : Fin M₁, U₁.pmf m₁ * mutualInfo ((Wslice (enc₁ m₁)).joint P₂) =
          ∑ u₁ : Fin m → X₁, P₁.pmf u₁ * mutualInfo ((Wslice u₁).joint P₂) := by
        unfold P₁ ProbDist.map; dsimp only
        symm
        trans (∑ u₁ : Fin m → X₁, ∑ m₁ : Fin M₁,
            if enc₁ m₁ = u₁ then U₁.pmf m₁ * mutualInfo ((Wslice u₁).joint P₂) else 0)
        · refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_eq_single (enc₁ m₁)]
          · simp
          · intro u₁ _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpush, ← condMutualInfo_mixDist P₁ (fun u₁ => (Wslice u₁).joint P₂)]
      dsimp only [shortJ_S]
      congr 1
      have hJ := shortBlockJoint_eq_effDMC W hd P₁ P₂ e₁ e₂ he₁ he₂
      have hre : (shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => (t.2.1, t.2.2, t.1)) =
          ((shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => ((t.1, t.2.1), t.2.2))).map
            (fun t => (t.1.2, t.2, t.1.1)) := by
        rw [map_comp_eq]; rfl
      rw [hre, hJ]
      unfold ProbDist.map DMC.joint ProbDist.prod mixDist Wslice
      congr; funext ⟨u₂, z, u₁⟩; dsimp only
      rw [Finset.sum_eq_single ((u₁, u₂), z)]
      · simp only [↓reduceIte]; ring
      · intro t _ hne; split_ifs with h
        · exfalso; apply hne
          rcases t with ⟨⟨a, b⟩, c⟩; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlog2 : 0 ≤ log2 (M₂ : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₂)) (Real.log_pos (by norm_num)).le
    unfold condEntropy at hf
    unfold mutualInfo at hmi_eq
    dsimp only [rateSum]
    rw [hHR₂] at hmi_eq
    rw [Fintype.card_fin] at hf
    rw [hpe_eq] at herr_le
    nlinarith

private lemma asyncMacBlockError_eq_of_d_eq {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d d' M₁ M₂ : ℕ} (hd : d < m) (hd' : d' < m) (h : d = d')
    (enc₁ : Fin M₁ → Fin m → X₁) (enc₂ : Fin M₂ → Fin m → X₂)
    (dec : (Fin (m + d') → Y) → Fin M₁ × Fin M₂)
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d) :
    asyncMacBlockError W hd enc₁ enc₂ (fun z => dec (fun j => z ⟨j.val, by omega⟩)) e₁ e₂ he₁ he₂ =
    asyncMacBlockError W hd' enc₁ enc₂ dec e₁ e₂ (h ▸ he₁) (h ▸ he₂) := by
  subst h; rfl

private lemma shortF_S_nonneg {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm1 : 1 ≤ m) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) (S : SubsetId) :
    0 ≤ shortF_S W α hα0 hα1 m hm1 P₁ P₂ S := by
  unfold shortF_S shortMinJ_S
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_nonneg (div_nonneg ?_ hm_pos.le) ?_
  · have : (Nat.floor (α * (m : ℝ)) : ℝ) > α * (m : ℝ) - 1 := by
      linarith [Nat.lt_floor_add_one (α * (m : ℝ))]
    linarith
  · rw [Finset.le_inf'_iff]; intro e _
    cases S with
    | s1 => exact condMutualInfo_nonneg _
    | s2 => exact condMutualInfo_nonneg _
    | s12 => exact mutualInfo_nonneg _

set_option maxHeartbeats 400000 in
/-- The converse can restrict the short lengths to any set with arbitrarily large
lengths of arbitrarily small fractional delay. -/
theorem theorem1_converse_restrict_lengths
    {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (validLength : ℕ → Prop)
    (hselect : ∀ (N K : ℕ), 1 ≤ N → 1 ≤ K →
      ∃ m, N ≤ m ∧ validLength m ∧ Int.fract (α * (m : ℝ)) < 1 / (K : ℝ)) :
    partAsyncMacCapacityRegion W α ⊆
      closure {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
        ∃ (m : ℕ) (hm : 1 ≤ m) (_ : validLength m)
          (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)),
          ∀ S : SubsetId, rateSum S r.1 r.2 ≤ shortF_S W α hα0 hα1 m hm P₁ P₂ S} := by
  -- Since `multiLetterRegion` is closed, it suffices to show every achievable pair lies in it.
  apply closure_minimal _ isClosed_closure
  rintro ⟨R₁, R₂⟩ ⟨hR₁, hR₂, hach⟩
  rw [Metric.mem_closure_iff]
  intro δ hδ
  -- Choose `ε` small enough and `m` large enough with `θ_m = Int.fract (α * m)` small enough
  let ε : ℝ := min (1 / 2) (δ / (8 * (R₁ + R₂ + 2)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  obtain ⟨N, hN1, hN⟩ := hach ε hε_pos
  -- Choose K ≥ 1 so `1 / K ≤ δ / (8 * (R₁ + R₂ + 2))` and `N' ≥ N` so `3 / N' ≤ δ / 4`
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (8 * (R₁ + R₂ + 2) / δ))
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    exact_mod_cast this.le
  obtain ⟨N', hN'⟩ := exists_nat_gt (max (N : ℝ) (12 / δ))
  have hN'_ge_N : N ≤ N' := by
    have : (N : ℝ) < (N' : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN'
    exact_mod_cast this.le
  have hN'1 : 1 ≤ N' := le_trans hN1 hN'_ge_N
  obtain ⟨m, hm_ge, hm_valid, hfr⟩ := hselect N' K hN'1 hK1
  have hm_ge_N : N ≤ m := le_trans hN'_ge_N hm_ge
  have hm1 : 1 ≤ m := le_trans hN1 hm_ge_N
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨enc₁, enc₂, dec, herr⟩ := hN m hm_ge_N
  let d_m := Nat.floor (α * (m : ℝ))
  have hd_lt : d_m < m := by
    have : α * (m : ℝ) < (m : ℝ) := by nlinarith
    exact (Nat.floor_lt (by positivity)).mpr this
  have hd_min : min d_m (m - 1) = d_m := min_eq_left (by omega)
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R₁)))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R₂)))
  have hM₁ : 0 < M₁ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  have hM₂ : 0 < M₂ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  let P₁ := (ProbDist.uniform (α := Fin M₁)).map enc₁
  let P₂ := (ProbDist.uniform (α := Fin M₂)).map enc₂
  -- Lower bound `log2 M_i ≥ m * R_i - 1`
  have hlogM : ∀ (R : ℝ), 0 ≤ R →
      (m : ℝ) * R - 1 ≤ log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R))) : ℕ) : ℝ) := by
    intro R hR
    have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hm_pos.le hR)
    have hfl_ge : (2 : ℝ) ^ ((m : ℝ) * R) / 2 ≤ ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R))) : ℕ) : ℝ) := by
      by_cases h2 : (2 : ℝ) ^ ((m : ℝ) * R) < 2
      · have : (2 : ℝ) ^ ((m : ℝ) * R) / 2 < 1 := by linarith
        have h1 : (1 : ℝ) ≤ ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R))) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_max_left 1 _
        linarith
      · push_neg at h2
        have hfl : (2 : ℝ) ^ ((m : ℝ) * R) - 1 ≤ (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R)) : ℝ) := by
          linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ ((m : ℝ) * R))]
        have hmax : (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R)) : ℝ) ≤
            ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R))) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_max_right 1 _
        linarith
    have hlog_mono : log2 ((2 : ℝ) ^ ((m : ℝ) * R) / 2) ≤
        log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R))) : ℕ) : ℝ) := by
      unfold log2
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hfl_ge) (Real.log_pos (by norm_num)).le
    have hlog_lhs : log2 ((2 : ℝ) ^ ((m : ℝ) * R) / 2) = (m : ℝ) * R - 1 := by
      unfold log2
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)]
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2_ne]
    linarith
  -- Show `rateSum S R₁ R₂ ≤ shortF_S W α hα0 hα1 m hm1 P₁ P₂ S + δ / 2` for every `S`
  have hbound : ∀ S : SubsetId,
      rateSum S R₁ R₂ ≤ shortF_S W α hα0 hα1 m hm1 P₁ P₂ S + δ / 2 := by
    intro S
    -- Bound `shortMinJ_S` from below using `multiletter_fano_bound`
    have hmin_ge : (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
        shortMinJ_S W hd_lt P₁ P₂ S := by
      unfold shortMinJ_S
      rw [Finset.le_inf'_iff]
      intro e _
      have he1 : e.1.val ≤ d_m := Nat.lt_succ_iff.mp e.1.isLt
      have he2 : e.2.val ≤ d_m := Nat.lt_succ_iff.mp e.2.isLt
      let dec' : (Fin (m + d_m) → Y) → Fin M₁ × Fin M₂ := fun z =>
        dec (fun j => z ⟨j.val, by omega⟩)
      have hf := multiletter_fano_bound W hd_lt hM₁ hM₂ enc₁ enc₂ dec' e.1.val e.2.val he1 he2 S
      have herr_e : asyncMacBlockError W hd_lt enc₁ enc₂ dec' e.1.val e.2.val he1 he2 ≤ ε := by
        rw [asyncMacBlockError_eq_of_d_eq W hd_lt (by omega) hd_min.symm enc₁ enc₂ dec e.1.val e.2.val he1 he2]
        exact herr e.1.val e.2.val _ _
      have hrate_nn : 0 ≤ rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) := by
        have h1 : 0 ≤ log2 (M₁ : ℝ) := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁)) (Real.log_pos (by norm_num)).le
        have h2 : 0 ≤ log2 (M₂ : ℝ) := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₂)) (Real.log_pos (by norm_num)).le
        cases S <;> dsimp [rateSum] <;> linarith
      nlinarith
    have htheta : α * (m : ℝ) - (d_m : ℝ) = Int.fract (α * (m : ℝ)) := by
      have hfl_eq : (d_m : ℤ) = ⌊α * (m : ℝ)⌋ :=
        (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le (by positivity : (0 : ℝ) ≤ α * (m : ℝ)),
          by exact_mod_cast Nat.lt_floor_add_one (α * (m : ℝ))⟩).symm
      rw [Int.fract, ← hfl_eq]; push_cast; ring
    have htheta_nn : 0 ≤ Int.fract (α * (m : ℝ)) := Int.fract_nonneg _
    have htheta_lt1 : Int.fract (α * (m : ℝ)) < 1 := Int.fract_lt_one _
    have htheta_le : Int.fract (α * (m : ℝ)) ≤ δ / (8 * (R₁ + R₂ + 2)) := by
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hKgt : 8 * (R₁ + R₂ + 2) / δ < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
      have h1 : 1 / (K : ℝ) ≤ δ / (8 * (R₁ + R₂ + 2)) := by
        rw [div_le_div_iff₀ hKpos (by linarith)]
        have := (div_lt_iff₀ hδ).mp hKgt
        linarith
      linarith
    have h1m_pos : 0 < 1 - Int.fract (α * (m : ℝ)) := by linarith
    have hF_ge : shortF_S W α hα0 hα1 m hm1 P₁ P₂ S ≥
        ((1 - Int.fract (α * (m : ℝ))) / (m : ℝ)) *
          ((1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1) := by
      unfold shortF_S
      dsimp only
      rw [htheta]
      exact mul_le_mul_of_nonneg_left hmin_ge (div_nonneg h1m_pos.le hm_pos.le)
    have hrate_log : (m : ℝ) * rateSum S R₁ R₂ - 2 ≤ rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) := by
      have h1 := hlogM R₁ hR₁
      have h2 := hlogM R₂ hR₂
      cases S <;> dsimp [rateSum] <;> linarith
    have hrate_le : rateSum S R₁ R₂ ≤ R₁ + R₂ := by
      cases S <;> dsimp [rateSum] <;> linarith
    have hrate_nn : 0 ≤ rateSum S R₁ R₂ := by
      cases S <;> dsimp [rateSum] <;> linarith
    have hm_gt : 12 / δ < (m : ℝ) := by
      have h1 : 12 / δ < (N' : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN'
      have h2 : (N' : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
      linarith
    have h3m_le : 3 / (m : ℝ) ≤ δ / 4 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have := (div_lt_iff₀ hδ).mp hm_gt
      linarith
    have hε_le : ε ≤ δ / (8 * (R₁ + R₂ + 2)) := min_le_right _ _
    have hε_le1 : ε ≤ 1 / 2 := min_le_left _ _
    have hstep1 : ((1 - ε) * ((m : ℝ) * rateSum S R₁ R₂ - 2) - 1) / (m : ℝ) ≥
        (1 - ε) * rateSum S R₁ R₂ - 3 / (m : ℝ) := by
      have hnum : (1 - ε) * ((m : ℝ) * rateSum S R₁ R₂ - 2) - 1 ≥
          (m : ℝ) * ((1 - ε) * rateSum S R₁ R₂) - 3 := by nlinarith
      rw [ge_iff_le, sub_le_iff_le_add]
      have hdiv := div_le_div_of_nonneg_right hnum hm_pos.le
      rw [sub_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
      linarith
    have hstep2 : (1 - Int.fract (α * (m : ℝ))) * ((1 - ε) * rateSum S R₁ R₂ - 3 / (m : ℝ)) ≥
        rateSum S R₁ R₂ - (Int.fract (α * (m : ℝ)) + ε) * rateSum S R₁ R₂ - 3 / (m : ℝ) := by
      nlinarith [mul_nonneg htheta_nn hε_pos.le, hrate_nn, div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hm_pos.le]
    have herr_sum : (Int.fract (α * (m : ℝ)) + ε) * rateSum S R₁ R₂ ≤ δ / 4 := by
      have h1 : Int.fract (α * (m : ℝ)) + ε ≤ δ / (4 * (R₁ + R₂ + 2)) := by
        have hhalf : δ / (8 * (R₁ + R₂ + 2)) + δ / (8 * (R₁ + R₂ + 2)) = δ / (4 * (R₁ + R₂ + 2)) := by
          field_simp; ring
        linarith
      have h2 : (Int.fract (α * (m : ℝ)) + ε) * rateSum S R₁ R₂ ≤
          (δ / (4 * (R₁ + R₂ + 2))) * (R₁ + R₂) :=
        mul_le_mul h1 hrate_le hrate_nn (by positivity)
      have h3 : (δ / (4 * (R₁ + R₂ + 2))) * (R₁ + R₂) ≤ δ / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      linarith
    have hcomb : ((1 - Int.fract (α * (m : ℝ))) / (m : ℝ)) *
        ((1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1) ≥
        rateSum S R₁ R₂ - δ / 2 := by
      have hmono : (1 - ε) * ((m : ℝ) * rateSum S R₁ R₂ - 2) - 1 ≤
          (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg h1m_pos.le hm_pos.le)
      have hlhs : ((1 - Int.fract (α * (m : ℝ))) / (m : ℝ)) * ((1 - ε) * ((m : ℝ) * rateSum S R₁ R₂ - 2) - 1) =
          (1 - Int.fract (α * (m : ℝ))) * (((1 - ε) * ((m : ℝ) * rateSum S R₁ R₂ - 2) - 1) / (m : ℝ)) := by ring
      have hstep12 : (1 - Int.fract (α * (m : ℝ))) * (((1 - ε) * ((m : ℝ) * rateSum S R₁ R₂ - 2) - 1) / (m : ℝ)) ≥
          (1 - Int.fract (α * (m : ℝ))) * ((1 - ε) * rateSum S R₁ R₂ - 3 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep1 h1m_pos.le
      linarith
    linarith
  -- Clip `R_i' := max 0 (R_i - δ / 2)`
  let R₁' := max 0 (R₁ - δ / 2)
  let R₂' := max 0 (R₂ - δ / 2)
  refine ⟨(R₁', R₂'), ⟨le_max_left _ _, le_max_left _ _, m, hm1, hm_valid, P₁, P₂, ?_⟩, ?_⟩
  · intro S
    have hS := hbound S
    have hF_nn : 0 ≤ shortF_S W α hα0 hα1 m hm1 P₁ P₂ S := shortF_S_nonneg W hα0 hα1 hm1 P₁ P₂ S
    cases S with
    | s1 =>
      dsimp only [rateSum, R₁'] at hS ⊢
      exact max_le hF_nn (by linarith)
    | s2 =>
      dsimp only [rateSum, R₂'] at hS ⊢
      exact max_le hF_nn (by linarith)
    | s12 =>
      dsimp only [rateSum, R₁', R₂'] at hS ⊢
      rcases le_total 0 (R₁ - δ / 2) with h1 | h1 <;> rcases le_total 0 (R₂ - δ / 2) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; linarith
      · rw [max_eq_right h1, max_eq_left h2]; linarith
      · rw [max_eq_left h1, max_eq_right h2]; linarith
      · rw [max_eq_left h1, max_eq_left h2]; linarith
  · -- `dist (R₁, R₂) (R₁', R₂') < δ` (max-norm on `ℝ × ℝ` is `≤ δ / 2 < δ`!)
    rw [dist_comm, Prod.dist_eq]
    have hd1 : dist R₁' R₁ ≤ δ / 2 := by
      rw [Real.dist_eq]; dsimp only [R₁']
      rcases le_total 0 (R₁ - δ / 2) with h1 | h1
      · rw [max_eq_right h1, abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left h1, abs_of_nonpos (by linarith)]; linarith
    have hd2 : dist R₂' R₂ ≤ δ / 2 := by
      rw [Real.dist_eq]; dsimp only [R₂']
      rcases le_total 0 (R₂ - δ / 2) with h2 | h2
      · rw [max_eq_right h2, abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left h2, abs_of_nonpos (by linarith)]; linarith
    exact lt_of_le_of_lt (max_le hd1 hd2) (by linarith)

/-- **Theorem 1 (Converse):** `C_α(W) ⊆ M_α(W)` for every finite DM-MAC `W` and `α ∈ (0, 1)`. -/
theorem theorem1_converse {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    partAsyncMacCapacityRegion W α ⊆ multiLetterRegion W α hα0 hα1 := by
  have h := theorem1_converse_restrict_lengths W hα0 hα1 (fun _ => True)
    (fun N K hN hK => by
      obtain ⟨m, hm, hfrac⟩ := exists_large_mul_fract_lt α hN hK
      exact ⟨m, hm, trivial, hfrac⟩)
  apply h.trans
  apply closure_mono
  rintro r ⟨hr₁, hr₂, m, hm, _, P₁, P₂, hb⟩
  exact ⟨hr₁, hr₂, m, hm, P₁, P₂, hb⟩

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

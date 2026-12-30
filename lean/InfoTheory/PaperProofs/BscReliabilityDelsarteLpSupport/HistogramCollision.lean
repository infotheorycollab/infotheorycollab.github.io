import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SampledPairSum

/-!
# Collision probability for output histograms

Two independent words with the same product law have matching histograms with
probability at least `(m + 1) ⁻¹` to the power `|Y| - 1`. Omitting one symbol
count suffices because the counts sum to the word length.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private theorem finite_profile_collision {Ω Profile : Type*} [Fintype Ω] [Fintype Profile]
    [DecidableEq Profile] (profile : Ω → Profile) (q : Ω → ℝ) (hq : ∑ w, q w = 1)
    (hP : 0 < Fintype.card Profile) :
    1 / (Fintype.card Profile : ℝ) ≤
      ∑ w : Ω, ∑ w' : Ω, if profile w = profile w' then q w * q w' else 0 := by
  let μ (p : Profile) := ∑ w ∈ Finset.univ.filter (fun w => profile w = p), q w
  have hμ : ∑ p, μ p = 1 := by
    calc
      _ = ∑ w : Ω, ∑ p : Profile, if profile w = p then q w else 0 := by
        simp only [μ, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = _ := by simpa using hq
  have hbound : 1 / (Fintype.card Profile : ℝ) ≤ ∑ p, μ p ^ 2 := by
    have hcard : 0 < (Fintype.card Profile : ℝ) := by exact_mod_cast hP
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Profile => (1 : ℝ)) μ
    simp only [one_mul, hμ, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    exact (div_le_iff₀ hcard).mpr (by simpa only [mul_comm] using hcs)
  calc
    _ ≤ ∑ p : Profile, μ p ^ 2 := hbound
    _ = ∑ p : Profile, ∑ w : Ω, if profile w = p then q w * μ p else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pow_two]
      conv_lhs =>
        arg 1
        unfold μ
      rw [Finset.sum_mul, Finset.sum_filter]
    _ = ∑ w : Ω, q w * μ (profile w) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => by simp
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [μ, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w' _ => ?_
      by_cases h : profile w = profile w'
      · simp [h]
      · simp [h, Ne.symm h]

/-- Number of occurrences of each symbol in an output word. -/
def outputHistogram {Y : Type*} [DecidableEq Y] {m : ℕ} (x : Fin m → Y) (y : Y) : ℕ :=
  (Finset.univ.filter (fun t => x t = y)).card

private theorem prod_outputHistogram {Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    (x : Fin m → Y) (q : Y → ℝ) :
    (∏ i, q (x i)) = ∏ y : Y, q y ^ outputHistogram x y := by
  rw [← Finset.prod_fiberwise' Finset.univ x q]
  simp only [outputHistogram, Finset.prod_const]

/-- Products of symbol weights agree on words with the same histogram. -/
theorem prod_eq_of_outputHistogram_eq {Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    {x x' : Fin m → Y} (h : outputHistogram x = outputHistogram x') (q : Y → ℝ) :
    (∏ i, q (x i)) = ∏ i, q (x' i) := by
  rw [prod_outputHistogram, prod_outputHistogram, h]

private theorem sum_outputHistogram {Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    (x : Fin m → Y) : ∑ y, outputHistogram x y = m := by
  have hmap : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).MapsTo x (Finset.univ : Finset Y) :=
    fun i _ => Finset.mem_univ (x i)
  simpa only [outputHistogram, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise hmap).symm

private def truncatedHistogram {Y : Type*} [DecidableEq Y] {m : ℕ} (anchor : Y)
    (x : Fin m → Y) : {y : Y // y ≠ anchor} → Fin (m + 1) :=
  fun y => ⟨outputHistogram x y, Nat.lt_succ_of_le (by
    simpa only [outputHistogram, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun t => x t = y.val))⟩

private theorem truncatedHistogram_eq_iff {Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    (anchor : Y) {x y : Fin m → Y} :
    truncatedHistogram anchor x = truncatedHistogram anchor y ↔ outputHistogram x = outputHistogram y := by
  constructor
  · intro h
    have hOther (a : Y) (ha : a ≠ anchor) : outputHistogram x a = outputHistogram y a :=
      congrArg (fun f => (f ⟨a, ha⟩).val) h
    have hsum : ∑ a ∈ Finset.univ.erase anchor, outputHistogram x a =
        ∑ a ∈ Finset.univ.erase anchor, outputHistogram y a :=
      Finset.sum_congr rfl fun a ha => hOther a (Finset.mem_erase.mp ha).1
    have hx := Finset.add_sum_erase Finset.univ (outputHistogram x) (Finset.mem_univ anchor)
    have hy := Finset.add_sum_erase Finset.univ (outputHistogram y) (Finset.mem_univ anchor)
    rw [sum_outputHistogram] at hx hy
    funext a
    by_cases ha : a = anchor
    · subst a
      omega
    · exact hOther a ha
  · intro h
    funext a
    exact Fin.ext (congrFun h a.val)

/-- Two words drawn with the same product law collide on their histograms
with probability at least `1 / (m + 1)^(|Y| - 1)`. -/
theorem outputHistogram_collision_lower {Y : Type*} [Fintype Y] [DecidableEq Y]
    (anchor : Y) (m : ℕ) (q : Y → ℝ) (hq : ∑ y, q y = 1) :
    1 / ((m : ℝ) + 1) ^ (Fintype.card Y - 1) ≤
      ∑ x : Fin m → Y, ∑ x' : Fin m → Y,
        if outputHistogram x = outputHistogram x' then (∏ i, q (x i)) * (∏ i, q (x' i)) else 0 := by
  let Profile := {y : Y // y ≠ anchor} → Fin (m + 1)
  have hcard : Fintype.card Profile = (m + 1) ^ (Fintype.card Y - 1) := by
    simp [Profile, Fintype.card_subtype_compl]
  have hP : 0 < Fintype.card Profile := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have hqProduct : ∑ x : Fin m → Y, ∏ i, q (x i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) y => q y)]
    simp [hq]
  have h := finite_profile_collision (Profile := Profile) (truncatedHistogram anchor)
    (fun x : Fin m → Y => ∏ i, q (x i)) hqProduct hP
  have hweights :
      (∑ x : Fin m → Y, ∑ x' : Fin m → Y,
        if truncatedHistogram anchor x = truncatedHistogram anchor x' then
          (∏ i, q (x i)) * (∏ i, q (x' i)) else 0) =
      ∑ x : Fin m → Y, ∑ x' : Fin m → Y,
        if outputHistogram x = outputHistogram x' then (∏ i, q (x i)) * (∏ i, q (x' i)) else 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    exact ite_cond_congr (propext (truncatedHistogram_eq_iff (x := x) (y := x') anchor))
  rw [← hweights]
  simpa only [hcard, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h

/-- Equal-weight binary words have equally many disagreements in the two
orientations, and their distance is twice either orientation's size. -/
theorem equal_weight_disagreement_counts {n : ℕ} {x x' : Fin n → Bool}
    (hWeight : hammingWeight x = hammingWeight x') :
    ((Finset.univ.filter fun i => x i = false ∧ x' i = true).card =
      (Finset.univ.filter fun i => x i = true ∧ x' i = false).card) ∧
    hammingDist x x' = 2 * (Finset.univ.filter fun i => x i = false ∧ x' i = true).card := by
  have hbalance :
      (∑ i, ((if x i = false ∧ x' i = true then (1 : ℕ) else 0) +
        (if x i = true then 1 else 0))) =
      (∑ i, ((if x i = true ∧ x' i = false then (1 : ℕ) else 0) +
        (if x' i = true then 1 else 0))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hx : x i <;> cases hx' : x' i <;> simp
  have hdist :
      (∑ i, if x i ≠ x' i then (1 : ℕ) else 0) =
      ∑ i, ((if x i = false ∧ x' i = true then (1 : ℕ) else 0) +
        (if x i = true ∧ x' i = false then 1 else 0)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hx : x i <;> cases hx' : x' i <;> simp
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hbalance hdist
  unfold hammingWeight at hWeight
  unfold hammingDist
  omega

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

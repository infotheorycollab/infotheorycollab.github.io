module

public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.ErasureTree

/-!
# Classical erasure cylinders and shared-randomness converse

Counting the inputs of an erasure cylinder gives the modulo obstruction for full partitions
and a weighted-payoff cap for deterministic decoder tables. Every stochastic decoder is a
mixture over such tables. A linear all-erasure penalty then gives the finite-block endpoint
converse through a single Hellinger bound.
-/

@[expose] public section

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree

open Finset
open scoped Classical

variable {N n M : ℕ}

abbrev ErasureInput (N n : ℕ) := Fin n → Fin N
abbrev ErasureWord (N n : ℕ) := Fin n → Option (Fin N)

/-- Coordinates unconstrained by a cylinder. -/
abbrev FreeCoordinates (w : ErasureWord N n) := {i // w i = none}

private def fill (w : ErasureWord N n) (u : FreeCoordinates w → Fin N) : ErasureInput N n :=
  fun i => if h : w i = none then u ⟨i, h⟩ else (w i).get (by
    cases he : w i with
    | none => exact False.elim (h he)
    | some v => rfl)

private theorem fill_compatible (w : ErasureWord N n) (u : FreeCoordinates w → Fin N) :
    IsCompatible (fill w u) w := by
  intro i
  cases he : w i <;> simp [fill, he]

private theorem fill_injective (w : ErasureWord N n) : Function.Injective (fill w) := by
  intro u v h
  funext i
  simpa [fill, i.property] using congrFun h i.val

private theorem fill_restrict {w : ErasureWord N n} {x : ErasureInput N n}
    (hx : IsCompatible x w) : fill w (fun i => x i.val) = x := by
  funext i
  have hi := hx i
  cases he : w i with
  | none => simp [fill, he]
  | some a => simpa [fill, he] using (show a = x i by simpa [he] using hi)

/-- Filling free coordinates parameterizes all inputs compatible with a fixed erasure word. -/
private def cylinderEquiv (w : ErasureWord N n) :
    (FreeCoordinates w → Fin N) ≃ {x : ErasureInput N n // IsCompatible x w} :=
  Equiv.ofBijective (fun u => ⟨fill w u, fill_compatible w u⟩) ⟨
    fun _ _ he => fill_injective w (congrArg Subtype.val he),
    fun ⟨x, hx⟩ => ⟨fun i => x i.val, Subtype.ext (fill_restrict hx)⟩⟩

theorem freeCoordinates_card (w : ErasureWord N n) :
    Fintype.card (FreeCoordinates w) = n - erasureWeight w := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => (w i).isSome)
  have he : (Finset.univ.filter fun i => ¬ (w i).isSome) =
      Finset.univ.filter (fun i => w i = none) := by
    ext i
    cases w i <;> simp
  rw [he, ← Fintype.card_subtype (fun i : Fin n => w i = none)] at hc
  change (univ.filter fun i : Fin n => (w i).isSome).card +
    Fintype.card (FreeCoordinates w) = _ at hc
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  unfold erasureWeight
  omega

theorem cylinder_card (w : ErasureWord N n) :
    Fintype.card {x : ErasureInput N n // IsCompatible x w} = N ^ (n - erasureWeight w) := by
  rw [← Fintype.card_congr (cylinderEquiv w), Fintype.card_fun, Fintype.card_fin,
    freeCoordinates_card]

/-- Unique compatibility is exactly coverage by pairwise-disjoint cylinders. -/
theorem cylinder_partition_count {L : Type} [Fintype L] (w : L → ErasureWord N n)
    (h : ∀ x, ∃! l, IsCompatible x (w l)) :
    ∑ l, N ^ (n - erasureWeight (w l)) = N ^ n := by
  let f : (Σ l, FreeCoordinates (w l) → Fin N) → ErasureInput N n :=
    fun a => fill (w a.1) a.2
  have hi : Function.Injective f := by
    rintro ⟨l, u⟩ ⟨j, v⟩ he
    change fill (w l) u = fill (w j) v at he
    have hj : IsCompatible (fill (w l) u) (w j) := he.symm ▸ fill_compatible (w j) v
    have heq : l = j := (h _).unique (fill_compatible (w l) u) hj
    subst j
    have hu := fill_injective (w l) he
    subst v
    rfl
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨l, hl, _⟩ := h x
    exact ⟨⟨l, fun i => x i.val⟩, fill_restrict hl⟩
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
  simpa only [ErasureInput, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin,
    freeCoordinates_card] using he

/-- Theorem 3(b), with coverage and pairwise incompatibility as hypotheses. -/
theorem cylinder_partition_card_modEq (hN : 2 ≤ N) (L : Finset (ErasureWord N n))
    (h : ∀ x, ∃! l : L, IsCompatible x l.val) : L.card ≡ 1 [MOD (N - 1)] := by
  apply mod_N_sub_one_obstruction hN L
  rw [← Finset.sum_coe_sort]
  exact cylinder_partition_count Subtype.val h

/-- The outcome that erases all coordinates. -/
def allErased : ErasureWord N n := fun _ => none

private theorem weight_le (y : ErasureWord N n) : erasureWeight y ≤ n := by
  unfold erasureWeight
  calc
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

private theorem weight_allErased : erasureWeight (allErased : ErasureWord N n) = 0 := by
  simp [erasureWeight, allErased]

private def compatibleMass (E : ClassicalChannel (ErasureInput N n) (Fin M))
    (m : Fin M) (y : ErasureWord N n) : ℝ :=
  ∑ x : ErasureInput N n, if IsCompatible x y then E.prob x m else 0

private theorem mass_nonneg (E : ClassicalChannel (ErasureInput N n) (Fin M))
    (m : Fin M) (y : ErasureWord N n) :
    0 ≤ compatibleMass E m y := sum_nonneg fun x _ => by
  split_ifs
  · exact E.nonneg _ _
  · exact le_rfl

private theorem prob_le_one {X Y : Type} [Fintype X] [Fintype Y]
    (Q : ClassicalChannel X Y) (x : X) (y : Y) : Q.prob x y ≤ 1 := by
  rw [← Q.sum_one x]
  exact single_le_sum (fun z _ => Q.nonneg x z) (mem_univ y)

private theorem mass_le_card (E : ClassicalChannel (ErasureInput N n) (Fin M))
    (m : Fin M) (y : ErasureWord N n) :
    compatibleMass E m y ≤ (N : ℝ) ^ (n - erasureWeight y) := by
  unfold compatibleMass
  rw [← sum_filter]
  calc
    _ ≤ ∑ _x : ErasureInput N n with IsCompatible _x y, (1 : ℝ) :=
      sum_le_sum fun x _ => prob_le_one E x m
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype (fun x => IsCompatible x y)]
      rw [cylinder_card, Nat.cast_pow]

private theorem mass_le_sum (E : ClassicalChannel (ErasureInput N n) (Fin M))
    (m : Fin M) (y : ErasureWord N n) :
    compatibleMass E m y ≤ ∑ x : ErasureInput N n, E.prob x m := by
  apply sum_le_sum
  intro x _
  split_ifs
  · exact le_rfl
  · exact E.nonneg _ _

private theorem mass_allErased (E : ClassicalChannel (ErasureInput N n) (Fin M)) (m : Fin M) :
    compatibleMass E m allErased = ∑ x : ErasureInput N n, E.prob x m := by
  simp [compatibleMass, IsCompatible, allErased]

private def zeroMass (E : ClassicalChannel (ErasureInput N n) (Fin M))
    (g : Fin M → ErasureWord N n) : ℝ :=
  (∑ m with g m = allErased, compatibleMass E m (g m)) / (N : ℝ) ^ n

private def positiveMoment (E : ClassicalChannel (ErasureInput N n) (Fin M))
    (g : Fin M → ErasureWord N n) : ℝ :=
  (∑ m with g m ≠ allErased, (N : ℝ) ^ erasureWeight (g m) * compatibleMass E m (g m)) /
    (N : ℝ) ^ n

private theorem message_cap (hN : 0 < N) (E : ClassicalChannel (ErasureInput N n) (Fin M))
    (g : Fin M → ErasureWord N n) (m : Fin M) :
    (N : ℝ) ^ erasureWeight (g m) * compatibleMass E m (g m) / (N : ℝ) ^ n ≤ 1 := by
  have hD : 0 < (N : ℝ) ^ n := by positivity
  rw [div_le_one hD]
  calc
    _ ≤ (N : ℝ) ^ erasureWeight (g m) * (N : ℝ) ^ (n - erasureWeight (g m)) :=
      mul_le_mul_of_nonneg_left (mass_le_card E m (g m)) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (weight_le (g m))]

private theorem positiveMoment_le (hN : 0 < N)
    (E : ClassicalChannel (ErasureInput N n) (Fin M)) (g : Fin M → ErasureWord N n) :
    positiveMoment E g ≤ ((univ.filter fun m => g m ≠ allErased).card : ℝ) := by
  unfold positiveMoment
  rw [sum_div]
  calc
    _ ≤ ∑ _m with g _m ≠ allErased, (1 : ℝ) :=
      sum_le_sum fun m _ => message_cap hN E g m
    _ = _ := by simp

private theorem positiveMoment_le_complement (hN : 0 < N)
    (E : ClassicalChannel (ErasureInput N n) (Fin M)) (g : Fin M → ErasureWord N n) :
    positiveMoment E g ≤ (N : ℝ) ^ n * (1 - zeroMass E g) := by
  have hD : 0 < (N : ℝ) ^ n := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum : (∑ m : Fin M, ∑ x : ErasureInput N n, E.prob x m) = (N : ℝ) ^ n := by
    rw [sum_comm]
    simp [E.sum_one, ErasureInput]
  have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin M)))
    (p := fun m => g m = allErased) (f := fun m => ∑ x : ErasureInput N n, E.prob x m)
  have hz : (N : ℝ) ^ n * zeroMass E g =
      ∑ m with g m = allErased, ∑ x : ErasureInput N n, E.prob x m := by
    unfold zeroMass
    rw [mul_div_cancel₀ _ hD.ne']
    refine sum_congr rfl fun m hm => ?_
    rw [(mem_filter.mp hm).2, mass_allErased]
  unfold positiveMoment
  rw [sum_div, mul_sub, mul_one, hz]
  conv_rhs => rw [← hsum, ← hsplit, add_sub_cancel_left]
  have h : ∀ m : Fin M, (N : ℝ) ^ erasureWeight (g m) * compatibleMass E m (g m) / (N : ℝ) ^ n ≤
      ∑ x : ErasureInput N n, E.prob x m := by
    intro m
    rw [div_le_iff₀ hD, mul_comm _ ((N : ℝ) ^ n)]
    exact mul_le_mul (pow_le_pow_right₀ hN1 (weight_le (g m))) (mass_le_sum E m (g m))
      (mass_nonneg E m _) hD.le
  simpa only [add_sub_cancel_left] using
    (sum_le_sum fun m (_ : m ∈ univ.filter (fun m => g m ≠ allErased)) => h m)

private theorem deterministic_decoder_deficit (hN : 0 < N) (hM1 : 1 ≤ M) (hMN : M ≤ N ^ n)
    (E : ClassicalChannel (ErasureInput N n) (Fin M)) (g : Fin M → ErasureWord N n) :
    zeroMass E g + positiveMoment E g ≤ (M : ℝ) -
      (((M : ℝ) - 1) / ((N : ℝ) ^ n - (M : ℝ) + 1)) * zeroMass E g := by
  have hz : 0 ≤ zeroMass E g :=
    div_nonneg (sum_nonneg fun m _ => mass_nonneg E m _) (by positivity)
  apply single_branch_weight_moment_ineq hM1 hMN _ _ hz
  have hcount := positiveMoment_le hN E g
  by_cases he : ∃ m, g m = allErased
  · obtain ⟨m, hm⟩ := he
    have hsub : (univ.filter fun a => g a ≠ allErased) ⊆ (univ : Finset (Fin M)).erase m := by
      intro a ha
      have hne := (mem_filter.mp ha).2
      exact mem_erase.mpr ⟨fun e => hne (e ▸ hm), mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hcard
    have hcard' : ((univ.filter fun a => g a ≠ allErased).card : ℝ) ≤ (M : ℝ) - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show (univ.filter fun a => g a ≠ allErased).card + 1 ≤ M by omega)
    exact Or.inr ⟨hcount.trans hcard', positiveMoment_le_complement hN E g⟩
  · left
    have he' : ∀ m, g m ≠ allErased := fun m hm => he ⟨m, hm⟩
    have hzero : zeroMass E g = 0 := by simp [zeroMass, he']
    refine ⟨hzero, ?_⟩
    simpa [hzero, he'] using hcount

/-- The uniform-input weighted payoff used in the erasure endpoint converse. The second term
charges the all-erased output for consuming a decoder slot. -/
def erasurePayoff (c : ℝ) (x : ErasureInput N n) (y : ErasureWord N n) : ℝ :=
  (if IsCompatible x y then (N : ℝ) ^ erasureWeight y else 0) +
    if y = allErased then c else 0

private theorem deterministic_payoff_eq
    (E : ClassicalChannel (ErasureInput N n) (Fin M)) (g : Fin M → ErasureWord N n) (c : ℝ) :
    (∑ x, ∑ m, E.prob x m * erasurePayoff c x (g m)) / (N : ℝ) ^ n =
      zeroMass E g + positiveMoment E g + c * zeroMass E g := by
  have hterm (m : Fin M) :
      (∑ x, E.prob x m * erasurePayoff c x (g m)) =
        (N : ℝ) ^ erasureWeight (g m) * compatibleMass E m (g m) +
        if g m = allErased then c * compatibleMass E m (g m) else 0 := by
    unfold erasurePayoff compatibleMass
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun x _ => by split_ifs <;> ring
    · by_cases he : g m = allErased
      · simp [he, IsCompatible, allErased, mul_comm]
      · simp [he]
  rw [Finset.sum_comm]
  simp_rw [hterm]
  rw [sum_add_distrib, ← sum_filter (p := fun m => g m = allErased), ← mul_sum, add_div, mul_div_assoc]
  have hs := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin M)))
    (p := fun m => g m = allErased)
    (f := fun m => (N : ℝ) ^ erasureWeight (g m) * compatibleMass E m (g m))
  have hw : (∑ m with g m = allErased, (N : ℝ) ^ erasureWeight (g m) * compatibleMass E m (g m)) =
      ∑ m with g m = allErased, compatibleMass E m (g m) := by
    refine sum_congr rfl fun m hm => ?_
    rw [(mem_filter.mp hm).2, weight_allErased, pow_zero, one_mul]
  rw [← hs, hw, add_div]
  rfl

private theorem deterministic_payoff_le (hN : 0 < N) (hM1 : 1 ≤ M) (hMN : M ≤ N ^ n)
    (E : ClassicalChannel (ErasureInput N n) (Fin M)) (g : Fin M → ErasureWord N n) :
    ∑ x, ∑ m, E.prob x m * erasurePayoff
      (((M : ℝ) - 1) / ((N : ℝ) ^ n - (M : ℝ) + 1)) x (g m) ≤ (M : ℝ) * (N : ℝ) ^ n := by
  apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ n)).mp
  rw [deterministic_payoff_eq]
  linarith only [deterministic_decoder_deficit hN hM1 hMN E g]

/-- Expanding independent draws for each message expresses any stochastic decoder as a
finite mixture of deterministic decoder tables. -/
private theorem decoder_payoff_le
    {X Y : Type} [Fintype X] [Fintype Y]
    (E : ClassicalChannel X (Fin M)) (B : ClassicalChannel (Fin M) Y)
    (payoff : X → Y → ℝ) (a : ℝ)
    (h : ∀ g : Fin M → Y, (∑ x, ∑ m, E.prob x m * payoff x (g m)) ≤ a) :
    (∑ x, ∑ y, (∑ m, E.prob x m * B.prob m y) * payoff x y) ≤ a := by
  let μ (g : Fin M → Y) := ∏ m : Fin M, B.prob m (g m)
  have hμ g : 0 ≤ μ g := prod_nonneg fun m _ => B.nonneg _ _
  have hμsum : ∑ g, μ g = 1 := by
    dsimp [μ]
    rw [← Fintype.prod_sum]
    simp [B.sum_one]
  have hmarginal (m : Fin M) (y : Y) :
      ∑ g : Fin M → Y, (if g m = y then μ g else 0) = B.prob m y := by
    calc
      _ = ∑ g : Fin M → Y, ∏ i : Fin M, (if i = m ∧ g i ≠ y then 0 else B.prob i (g i)) := by
        refine sum_congr rfl fun g _ => ?_
        by_cases hg : g m = y
        · rw [ite_eq_left hg]
          exact prod_congr rfl fun i _ => by
            split_ifs with hi
            · exact (hi.2 (hi.1 ▸ hg)).elim
            · rfl
        · rw [ite_eq_right hg]
          exact (prod_eq_zero (mem_univ m) (by simp [hg])).symm
      _ = _ := by
        rw [← Fintype.prod_sum (fun i : Fin M => fun z : Y =>
          if i = m ∧ z ≠ y then (0 : ℝ) else B.prob i z)]
        rw [prod_eq_single m]
        · simp
        · intro i _ hi
          simp [hi, B.sum_one]
        · exact fun hm => (hm (mem_univ m)).elim
  have hexpect (x : X) (m : Fin M) :
      ∑ g : Fin M → Y, μ g * payoff x (g m) = ∑ y : Y, B.prob m y * payoff x y := by
    calc
      _ = ∑ g : Fin M → Y, ∑ y : Y, (if g m = y then μ g else 0) * payoff x y := by
        refine sum_congr rfl fun g _ => ?_
        rw [sum_eq_single (g m)]
        · simp
        · intro y _ hy
          simp [Ne.symm hy]
        · exact fun hm => (hm (mem_univ _)).elim
      _ = _ := by
        rw [sum_comm]
        simp_rw [← sum_mul, hmarginal]
  calc
    _ = ∑ x, ∑ m, E.prob x m * ∑ y, B.prob m y * payoff x y := by
      simp_rw [sum_mul, mul_sum, mul_assoc]
      exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ g, μ g * (∑ x, ∑ m, E.prob x m * payoff x (g m)) := by
      simp_rw [← hexpect, mul_sum]
      calc
        _ = ∑ x : X, ∑ g : Fin M → Y, ∑ m : Fin M, E.prob x m * (μ g * payoff x (g m)) :=
          sum_congr rfl fun x _ => sum_comm
        _ = ∑ g : Fin M → Y, ∑ x : X, ∑ m : Fin M, E.prob x m * (μ g * payoff x (g m)) := sum_comm
        _ = _ := sum_congr rfl fun g _ => sum_congr rfl fun x _ => sum_congr rfl fun m _ => by ring
    _ ≤ ∑ g, μ g * a := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (hμ g)
    _ = a := by rw [← sum_mul, hμsum, one_mul]

/-- Sharp first-moment deficit for every finite shared-randomness simulator with stochastic
local encoding and decoding. The sum divided by the number of inputs is the uniform-input
expectation of the adjusted payoff. -/
theorem sr_erasure_moment_deficit (hN : 0 < N) (hM1 : 1 ≤ M) (hMN : M ≤ N ^ n)
    (S : ClassicalSRSimulator (X := ErasureInput N n) (Y := ErasureWord N n) M) :
    (∑ x, ∑ y, S.toChannel.prob x y * erasurePayoff
      (((M : ℝ) - 1) / ((N : ℝ) ^ n - (M : ℝ) + 1)) x y) / (N : ℝ) ^ n ≤ M := by
  let c := (((M : ℝ) - 1) / ((N : ℝ) ^ n - (M : ℝ) + 1))
  have hD : 0 < (N : ℝ) ^ n := by positivity
  apply (div_le_iff₀ hD).mpr
  change (∑ x, ∑ y, (∑ r : Fin S.numBranches, S.weights r *
    ∑ m : Fin M, (S.enc r).prob x m * (S.dec r).prob m y) * erasurePayoff c x y) ≤ _
  calc
    _ = ∑ r : Fin S.numBranches, S.weights r *
          (∑ x, ∑ y, (∑ m : Fin M, (S.enc r).prob x m * (S.dec r).prob m y) * erasurePayoff c x y) := by
      simp_rw [sum_mul, mul_sum, sum_mul, mul_assoc]
      calc
        _ = ∑ x : ErasureInput N n, ∑ r : Fin S.numBranches, ∑ y : ErasureWord N n, ∑ m : Fin M,
            S.weights r * ((S.enc r).prob x m * ((S.dec r).prob m y * erasurePayoff c x y)) :=
          sum_congr rfl fun x _ => sum_comm
        _ = _ := sum_comm
    _ ≤ ∑ r : Fin S.numBranches, S.weights r * ((M : ℝ) * (N : ℝ) ^ n) := by
      refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (S.weights_nonneg r)
      exact decoder_payoff_le (S.enc r) (S.dec r) (erasurePayoff c) _
        (deterministic_payoff_le hN hM1 hMN (S.enc r))
    _ = _ := by rw [← sum_mul, S.weights_sum, one_mul]

private theorem erasure_power_zero_of_incompatible (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ErasureInput N n) (y : ErasureWord N n) (h : ¬ IsCompatible x y) :
    (classicalPower (classicalErasureChannel N p hp0 hp1) n).prob x y = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ i)
  cases hy : y i with
  | none => simp [hy] at hi
  | some a => simp [classicalErasureChannel, show a ≠ x i by simpa [hy] using hi]

private theorem erasure_power_weighted (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : ℝ) (x : ErasureInput N n) :
    (∑ y : ErasureWord N n, (classicalPower (classicalErasureChannel N p hp0 hp1) n).prob x y *
      (if IsCompatible x y then b ^ erasureWeight y else 0)) =
      ((1 - p) * b + p) ^ n := by
  let W := classicalErasureChannel N p hp0 hp1
  have hweight (y : ErasureWord N n) :
      b ^ erasureWeight y = ∏ i : Fin n, if (y i).isSome then b else 1 := by
    rw [← prod_filter]
    simp [erasureWeight]
  calc
    _ = ∑ y : ErasureWord N n, ∏ i : Fin n,
        W.prob (x i) (y i) * (if (y i).isSome then b else 1) := by
      refine sum_congr rfl fun y _ => ?_
      change (classicalPower W n).prob x y * _ = _
      rw [prod_mul_distrib, ← hweight]
      change (classicalPower W n).prob x y * _ = (classicalPower W n).prob x y * _
      split_ifs with hy
      · rfl
      · rw [erasure_power_zero_of_incompatible p hp0 hp1 x y hy, zero_mul, zero_mul]
    _ = _ := by
      rw [← Fintype.prod_sum (fun i : Fin n => fun z : Option (Fin N) =>
        W.prob (x i) z * (if z.isSome then b else 1))]
      simp [W, classicalErasureChannel, Fintype.sum_option, add_comm, mul_comm]

theorem erasure_power_payoff (hN : 0 < N) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) :
    (∑ x : ErasureInput N n, ∑ y : ErasureWord N n,
      (classicalPower (classicalErasureChannel N p hp0 hp1) n).prob x y * erasurePayoff c x y) /
      (N : ℝ) ^ n = ((1 - p) * (N : ℝ) + p) ^ n + c * p ^ n := by
  have hzero (x : ErasureInput N n) :
      (classicalPower (classicalErasureChannel N p hp0 hp1) n).prob x allErased = p ^ n := by
    simp [classicalPower, classicalErasureChannel, allErased]
  have hinner (x : ErasureInput N n) :
      (∑ y : ErasureWord N n,
        (classicalPower (classicalErasureChannel N p hp0 hp1) n).prob x y * erasurePayoff c x y) =
        ((1 - p) * (N : ℝ) + p) ^ n + c * p ^ n := by
    simp_rw [erasurePayoff, mul_add, sum_add_distrib, erasure_power_weighted]
    congr 1
    rw [sum_eq_single allErased]
    · simp [hzero, mul_comm]
    · intro y _ hy
      simp [hy]
    · exact fun hm => (hm (mem_univ _)).elim
  have hD : (N : ℝ) ^ n ≠ 0 := by positivity
  simp_rw [hinner]
  simp only [sum_const, card_univ, nsmul_eq_mul, ErasureInput, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, mul_div_cancel_left₀ _ hD]

/-- A classical erasure channel cannot be simulated exactly by shared randomness at the
integer max-information budget. Randomized local encoders and decoders are allowed. -/
theorem sr_no_exact_erasure_at_budget (hN : 2 ≤ N) (hM : 2 ≤ M) (hMN : M ≤ N ^ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hbudget : (M : ℝ) = ((1 - p) * (N : ℝ) + p) ^ n)
    (S : ClassicalSRSimulator (X := ErasureInput N n) (Y := ErasureWord N n) M) :
    S.toChannel ≠ classicalPower (classicalErasureChannel N p hp0.le hp1) n := by
  intro he
  have hN0 : 0 < N := by omega
  have hd := sr_erasure_moment_deficit hN0 (by omega : 1 ≤ M) hMN S
  rw [he, erasure_power_payoff hN0, ← hbudget] at hd
  have hMp : (1 : ℝ) < M := by exact_mod_cast hM
  have hDb : (M : ℝ) ≤ (N : ℝ) ^ n := by exact_mod_cast hMN
  have hpos : 0 < (((M : ℝ) - 1) / ((N : ℝ) ^ n - (M : ℝ) + 1)) * p ^ n :=
    mul_pos (div_pos (sub_pos.mpr hMp) (by linarith)) (pow_pos hp0 _)
  linarith

private theorem classical_channel_distance_ge_row {X Y : Type} [Fintype X] [Fintype Y]
    (W Q : ClassicalChannel X Y) (x : X) :
    classicalPurifiedDist (W.prob x) (Q.prob x) ≤ classicalChannelPurifiedDist W Q := by
  unfold classicalChannelPurifiedDist
  refine le_csSup ?_ ?_
  · refine ⟨1, ?_⟩
    rintro r ⟨z, rfl⟩
    unfold classicalPurifiedDist
    apply (Real.sqrt_le_left (by norm_num : 0 ≤ (1 : ℝ))).mpr
    apply max_le <;> nlinarith [sq_nonneg (classicalFidelity (W.prob z) (Q.prob z))]
  · exact ⟨x, rfl⟩

private theorem erasurePayoff_second_moment_le (hN : 0 < N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : ℝ} (hc : 0 ≤ c) (x : ErasureInput N n) :
    (∑ y : ErasureWord N n, (erasurePayoff c x y) ^ 2 *
      (classicalPower (classicalErasureChannel N p hp0 hp1) n).prob x y) ≤
      (1 + c) ^ 2 * ((1 - p) * (N : ℝ) ^ 2 + p) ^ n := by
  let W := classicalPower (classicalErasureChannel N p hp0 hp1) n
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ ∑ y : ErasureWord N n, (1 + c) ^ 2 * (W.prob x y *
        (if IsCompatible x y then ((N : ℝ) ^ 2) ^ erasureWeight y else 0)) := by
      refine sum_le_sum fun y _ => ?_
      by_cases hcomp : IsCompatible x y
      · rw [ite_eq_left hcomp]
        have hge : 1 ≤ (N : ℝ) ^ erasureWeight y := one_le_pow₀ hN1
        have hpay : 0 ≤ erasurePayoff c x y ∧
            erasurePayoff c x y ≤ (1 + c) * (N : ℝ) ^ erasureWeight y := by
          unfold erasurePayoff
          rw [ite_eq_left hcomp]
          split_ifs <;> constructor <;> nlinarith
        have hs := pow_le_pow_left₀ hpay.1 hpay.2 2
        rw [mul_pow, pow_right_comm (N : ℝ) (erasureWeight y) 2] at hs
        calc _ ≤ ((1 + c) ^ 2 * ((N : ℝ) ^ 2) ^ erasureWeight y) * W.prob x y :=
              mul_le_mul_of_nonneg_right hs (W.nonneg _ _)
             _ = _ := by ring
      · have hz : W.prob x y = 0 := erasure_power_zero_of_incompatible p hp0 hp1 x y hcomp
        change (erasurePayoff c x y) ^ 2 * W.prob x y ≤ _
        simp [hz]
    _ = _ := by
      rw [← mul_sum]
      exact congrArg ((1 + c) ^ 2 * ·) (erasure_power_weighted p hp0 hp1 ((N : ℝ) ^ 2) x)

/-- Finite-block shared-randomness converse up to the max-information budget. -/
theorem sr_erasure_distance_at_budget (hN : 2 ≤ N) (hM : 2 ≤ M) (hMN : M ≤ N ^ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hbudget : (M : ℝ) ≤ ((1 - p) * (N : ℝ) + p) ^ n)
    (S : ClassicalSRSimulator (X := ErasureInput N n) (Y := ErasureWord N n) M) :
    ((M : ℝ) - 1) * p ^ n /
      (2 * Real.sqrt 2 * (N : ℝ) ^ n * Real.sqrt (((1 - p) * (N : ℝ) ^ 2 + p) ^ n)) ≤
    classicalChannelPurifiedDist (classicalPower (classicalErasureChannel N p hp0.le hp1) n)
      S.toChannel := by
  let D := (N : ℝ) ^ n
  let c := ((M : ℝ) - 1) / (D - (M : ℝ) + 1)
  let B := ((1 - p) * (N : ℝ) ^ 2 + p) ^ n
  let W := classicalPower (classicalErasureChannel N p hp0.le hp1) n
  let ε := classicalChannelPurifiedDist W S.toChannel
  have hN0 : 0 < N := by omega
  have hD : 0 < D := by dsimp [D]; positivity
  have hDb : (M : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hMN
  have hMpos : (1 : ℝ) < M := by exact_mod_cast hM
  have hcden : 0 < D - (M : ℝ) + 1 := by linarith
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hMpos.le) hcden.le
  have hB : 0 < B := by
    dsimp only [B]
    have h := mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg (N : ℝ))
    positivity
  have hε : 0 ≤ ε := (Real.sqrt_nonneg _).trans <|
    classical_channel_distance_ge_row W S.toChannel (fun _ => ⟨0, hN0⟩)
  have hμ (x : ErasureInput N n) (y : ErasureWord N n) : 0 ≤ erasurePayoff c x y := by
    unfold erasurePayoff
    split_ifs <;> positivity
  let C := 2 * Real.sqrt 2 * ε * ((1 + c) * Real.sqrt B)
  have hrow (x : ErasureInput N n) :
      ∑ y, erasurePayoff c x y * (W.prob x y - S.toChannel.prob x y) ≤ C := by
    have hhell := EndpointConverse.hellinger_weighted_diff_le
      (W.prob x) (S.toChannel.prob x) (erasurePayoff c x)
      (W.nonneg x) (S.toChannel.nonneg x) (hμ x) (W.sum_one x) (S.toChannel.sum_one x)
      hε (classical_channel_distance_ge_row W S.toChannel x)
    have hs := Real.sqrt_le_sqrt (erasurePayoff_second_moment_le hN0 hp0.le hp1 hc x)
    rw [show Real.sqrt ((1 + c) ^ 2 * B) = (1 + c) * Real.sqrt B by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]] at hs
    exact hhell.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hscore :
      ((∑ x, ∑ y, W.prob x y * erasurePayoff c x y) -
        (∑ x, ∑ y, S.toChannel.prob x y * erasurePayoff c x y)) / D ≤ C := by
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib, ← sub_mul, mul_comm _ (erasurePayoff c _ _)]
    apply (div_le_iff₀ hD).mpr
    calc
      _ ≤ ∑ _x : ErasureInput N n, C := sum_le_sum fun x _ => hrow x
      _ = _ := by simp [D, ErasureInput, mul_comm]
  have htarget := erasure_power_payoff hN0 p hp0.le hp1 c (n := n)
  have hsim := sr_erasure_moment_deficit hN0 (by omega : 1 ≤ M) hMN S
  change (∑ x, ∑ y, W.prob x y * erasurePayoff c x y) / D =
    ((1 - p) * (N : ℝ) + p) ^ n + c * p ^ n at htarget
  change (∑ x, ∑ y, S.toChannel.prob x y * erasurePayoff c x y) / D ≤ (M : ℝ) at hsim
  rw [sub_div, htarget] at hscore
  have hgap : c * p ^ n ≤ C := by linarith
  have hnormalize : c = ((M : ℝ) - 1) * (1 + c) / D := by
    dsimp [c]
    field_simp [hD.ne', hcden.ne']
    ring
  rw [hnormalize] at hgap
  dsimp only [C] at hgap
  have hfactor : 0 < (1 + c) / D := by positivity
  have hcancel : ((M : ℝ) - 1) * p ^ n ≤ (2 * Real.sqrt 2 * ε * Real.sqrt B * D) := by
    apply le_of_mul_le_mul_right _ hfactor
    convert hgap using 1 <;> field_simp [hD.ne']
  change (((M : ℝ) - 1) * p ^ n) / (2 * Real.sqrt 2 * D * Real.sqrt B) ≤ ε
  exact (div_le_iff₀ (by positivity)).mpr (by convert hcancel using 1; ring)

private def constantChannel {X Y : Type} [Fintype X] [Fintype Y] (y₀ : Y) :
    ClassicalChannel X Y where
  prob := fun _ y => if y = y₀ then 1 else 0
  nonneg := fun _ _ => by split_ifs <;> norm_num
  sum_one := fun _ => by simp

private def constantErasureSimulator (hM : 0 < M) :
    ClassicalSRSimulator (X := ErasureInput N n) (Y := ErasureWord N n) M where
  numBranches := 1
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  weights_sum := by simp
  enc := fun _ => constantChannel (⟨0, hM⟩ : Fin M)
  dec := fun _ => constantChannel allErased

/-- The same finite-block lower bound on the infimum over shared-randomness protocols. -/
theorem eps_sr_erasure_at_budget (hN : 2 ≤ N) (hM : 2 ≤ M) (hMN : M ≤ N ^ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hbudget : (M : ℝ) ≤ ((1 - p) * (N : ℝ) + p) ^ n) :
    ((M : ℝ) - 1) * p ^ n /
      (2 * Real.sqrt 2 * (N : ℝ) ^ n * Real.sqrt (((1 - p) * (N : ℝ) ^ 2 + p) ^ n)) ≤
    epsClassicalSR (classicalPower (classicalErasureChannel N p hp0.le hp1) n) M := by
  unfold epsClassicalSR
  refine le_csInf ?_ ?_
  · exact ⟨_, ⟨constantErasureSimulator (by omega : 0 < M), rfl⟩⟩
  · rintro err ⟨S, rfl⟩
    exact sr_erasure_distance_at_budget hN hM hMN hp0 hp1 hbudget S

open Filter Topology

private theorem upperExp_le_of_geometric (e : ℕ → ℝ) {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) (h : ∀ᶠ n in atTop, a * q ^ n ≤ e n) :
    upperExp e ≤ ((-Real.logb 2 q : ℝ) : EReal) := by
  let g (n : ℕ) := -Real.logb 2 a / (n : ℝ) - Real.logb 2 q
  have hg : Tendsto g atTop (𝓝 (-Real.logb 2 q)) := by
    simpa only [zero_sub] using
      (tendsto_const_div_atTop_nhds_zero_nat (-Real.logb 2 a)).sub
        (tendsto_const_nhds (x := Real.logb 2 q))
  have hge : Tendsto (fun n => (g n : EReal)) atTop (𝓝 ((-Real.logb 2 q : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hg
  unfold upperExp
  refine (limsup_le_limsup (v := fun n => (g n : EReal)) ?_).trans_eq hge.limsup_eq
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hnn : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hpos : 0 < a * q ^ n := mul_pos ha (pow_pos hq _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hn
  simp only [ne_of_gt hn0, ↓reduceIte, negLog2Error, not_le.mpr (hpos.trans_le hn), ← EReal.coe_div]
  apply EReal.coe_le_coe_iff.mpr
  apply (div_le_iff₀ hnn).mpr
  rw [Real.logb_mul ha.ne' (pow_ne_zero n hq.ne'), Real.logb_pow] at hlog
  dsimp [g]
  field_simp [hnn.ne']
  linarith

/-- The shared-randomness converse in Theorem 3(a) at the exact integer budget. -/
theorem sr_erasure_upper_exponent {K : ℕ} (hN : 3 ≤ N) (hK : 2 ≤ K) (hKN : K < N)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hKp : (K : ℝ) = (1 - p) * (N : ℝ) + p) :
    upperExpClassicalSR (classicalErasureChannel N p hp0.le hp1) (Real.logb 2 K) ≤
      (Real.logb 2 ((N : ℝ) / (p * (K : ℝ)) * Real.sqrt ((K : ℝ) * N + K - N)) : ℝ) := by
  let B := (1 - p) * (N : ℝ) ^ 2 + p
  let q := p * (K : ℝ) / ((N : ℝ) * Real.sqrt B)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hB : 0 < B := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _)) hp0
  have hq : 0 < q := by dsimp [q]; positivity
  have hB_eq : B = (K : ℝ) * N + K - N := by rw [hKp]; dsimp [B]; ring
  have hbud (n : ℕ) : msgBudget n (Real.logb 2 (K : ℝ)) = K ^ n := by
    unfold msgBudget
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hKpos, Real.rpow_natCast, ← Nat.cast_pow,
      Nat.floor_natCast]
  have hqlog : Real.logb 2 ((N : ℝ) / (p * (K : ℝ)) * Real.sqrt ((K : ℝ) * N + K - N)) =
      -Real.logb 2 q := by
    rw [← hB_eq, ← Real.logb_inv]
    congr 1
    dsimp [q]
    rw [inv_div, div_mul_eq_mul_div]
  rw [hqlog]
  unfold upperExpClassicalSR
  apply upperExp_le_of_geometric _ (by positivity : 0 < 1 / (4 * Real.sqrt 2)) hq
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [hbud n]
  have hM : 2 ≤ K ^ n :=
    hK.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < K) hn)
  have hNn : 0 < (N : ℝ) ^ n := by positivity
  have hkn : (K : ℝ) ^ n / 2 ≤ (K : ℝ) ^ n - 1 := by
    have h : (2 : ℝ) ≤ (K : ℝ) ^ n := by exact_mod_cast hM
    linarith
  have hbudget : ((K ^ n : ℕ) : ℝ) ≤ ((1 - p) * (N : ℝ) + p) ^ n := by
    push_cast
    rw [hKp]
  have heps := eps_sr_erasure_at_budget (by omega : 2 ≤ N) hM (Nat.pow_le_pow_left hKN.le n)
    hp0 hp1 hbudget
  have hsqrt : ∀ t : ℕ, Real.sqrt (B ^ t) = (Real.sqrt B) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hB.le t), ih, pow_succ]
  calc
    _ = ((K : ℝ) ^ n / 2) * p ^ n /
        (2 * Real.sqrt 2 * (N : ℝ) ^ n * Real.sqrt (B ^ n)) := by
      dsimp only [q]
      rw [hsqrt, div_pow, mul_pow, mul_pow]
      field_simp [hNpos.ne', (Real.sqrt_pos.2 hB).ne']
      ring
    _ ≤ _ := by
      apply le_trans _ heps
      push_cast
      change ((K : ℝ) ^ n / 2) * p ^ n / _ ≤ (((K : ℝ) ^ n - 1) * p ^ n) / _
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkn (by positivity)) (by positivity)

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents.ErasureTree

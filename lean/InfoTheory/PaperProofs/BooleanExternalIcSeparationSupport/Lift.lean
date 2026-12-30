import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Hit

/-! The search protocol extracted from a Boolean predictor. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

section Decoding

variable {n Ω : Type*} [Fintype n] [LinearOrder n]

/-- The `s`-th fixed coordinate of the sender's slice, or the default index. -/
def guess (i₀ : n) (P : Option (Slice n Ω)) (s : ℕ) : n :=
  match P with
  | some P => if h : s < P.J.card then P.J.orderEmbOfFin rfl ⟨s, h⟩ else i₀
  | none => i₀

open Classical in
/-- The unique element of a list with the received digest, or the default index. -/
def decodeIn {K : ℕ} (i₀ : n) (R : Option (Finset n)) (h : n → Hist K) (m : Hist K) : n :=
  match R with
  | some R => if hx : ∃! j, j ∈ R ∧ h j = m then hx.choose else i₀
  | none => i₀

theorem decodeIn_eq {K : ℕ} (i₀ : n) (R : Finset n) (h : n → Hist K) {i : n} (hi : i ∈ R)
    (hno : ∀ j ∈ R, j ≠ i → h j ≠ h i) : decodeIn i₀ (some R) h (h i) = i := by
  have hx : ∃! j, j ∈ R ∧ h j = h i := by
    refine ⟨i, ⟨hi, rfl⟩, fun j hj => ?_⟩
    by_contra hne
    exact hno j hj.1 hne hj.2
  unfold decodeIn
  simp only
  rw [dite_eq_left hx]
  exact hx.unique hx.choose_spec.1 ⟨hi, rfl⟩

end Decoding

section Hashing

variable {n : Type*} [Fintype n] [DecidableEq n] {K : ℕ}

/-- A uniform hash function has collision probability `2^{-K}` on distinct indices. -/
theorem collision_prob {i j : n} (hij : i ≠ j) :
    mean (fun h : n → Hist K => if h i = h j then (1 : ℝ) else 0) = (2 ^ K)⁻¹ := by
  have hN : (Fintype.card (Hist K) : ℝ) = 2 ^ K := by simp
  have h1 (h : n → Hist K) : (if h i = h j then (1 : ℝ) else 0) =
      ∑ m : Hist K, ∏ l, if l ∈ ({i, j} : Finset n) then (if h l = m then (1 : ℝ) else 0)
        else 1 := by
    simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair hij]
    rw [Finset.sum_eq_single (h j)]
    · simp
    · intro m _ hm
      simp [Ne.symm hm]
    · simp
  simp only [h1, mean_sum]
  have h2 (m : Hist K) : mean (fun h : n → Hist K => ∏ l,
      if l ∈ ({i, j} : Finset n) then (if h l = m then (1 : ℝ) else 0) else 1) =
        ((2 : ℝ) ^ K)⁻¹ ^ 2 := by
    rw [mean_pi (fun l a => if l ∈ ({i, j} : Finset n) then (if a = m then (1 : ℝ) else 0) else 1)]
    have h3 (l : n) : mean (fun a : Hist K => if l ∈ ({i, j} : Finset n) then
        (if a = m then (1 : ℝ) else 0) else 1) =
          if l ∈ ({i, j} : Finset n) then ((2 : ℝ) ^ K)⁻¹ else 1 := by
      split_ifs
      · simp [mean]
      · exact mean_const 1
    simp only [h3, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.card_pair hij]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  field_simp

open Classical in
/-- With `|R| ≤ 2^{K-2}` the digest of `i` is unique in `R` with probability at least `3/4`. -/
theorem no_collision_prob (R : Finset n) (i : n) (hR : 4 * R.card ≤ 2 ^ K) :
    3 / 4 ≤ mean (fun h : n → Hist K =>
      if ∀ j ∈ R, j ≠ i → h j ≠ h i then (1 : ℝ) else 0) := by
  have h1 : mean (fun h : n → Hist K => 1 - ∑ j ∈ R.erase i, if h j = h i then (1 : ℝ) else 0) ≤
      mean (fun h : n → Hist K => if ∀ j ∈ R, j ≠ i → h j ≠ h i then (1 : ℝ) else 0) := by
    refine mean_mono fun h => ?_
    have hnn : ∀ j ∈ R.erase i, (0 : ℝ) ≤ if h j = h i then 1 else 0 := fun j _ => by
      split_ifs <;> norm_num
    split_ifs with hc
    · linarith [Finset.sum_nonneg hnn]
    · push Not at hc
      obtain ⟨j, hj, hne, heq⟩ := hc
      have h2 := Finset.single_le_sum hnn (Finset.mem_erase.mpr ⟨hne, hj⟩)
      rw [ite_eq_left heq] at h2
      linarith
  refine le_trans ?_ h1
  rw [mean_sub, mean_const, mean_sum]
  have h2 : (∑ j ∈ R.erase i, mean (fun h : n → Hist K => if h j = h i then (1 : ℝ) else 0)) ≤
      1 / 4 := by
    rw [Finset.sum_congr rfl fun j hj => collision_prob (Finset.ne_of_mem_erase hj),
      Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 : ((R.erase i).card : ℝ) ≤ R.card := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have h4 : (4 : ℝ) * R.card ≤ 2 ^ K := by exact_mod_cast hR
    linarith
  linarith

end Hashing

theorem mean_triple {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → ℝ) (g : β → ℝ)
    (h : γ → ℝ) : mean (fun r : α × β × γ => f r.1 * (g r.2.1 * h r.2.2)) =
      mean f * (mean g * mean h) := by
  rw [mean_prod_type, ← mean_mul_right]
  congr 1
  funext a
  rw [mean_mul_left (f a) (fun r : β × γ => g r.1 * h r.2), mean_prod_type, ← mean_mul_right]
  congr 2
  funext b
  exact mean_mul_left (g b) h

/-- Indicator of a proposition. -/
def indProp (E : Prop) : ℝ := @ite ℝ E (Classical.propDecidable E) 1 0

theorem indProp_nonneg (E : Prop) : 0 ≤ indProp E := by
  unfold indProp
  split_ifs <;> norm_num

theorem indProp_of {E : Prop} (h : E) : indProp E = 1 := ite_eq_left h

theorem indProp_not {E : Prop} (h : ¬ E) : indProp E = 0 := ite_eq_right h

/-- Success probability of a protocol whose public and private coins are all uniform. -/
theorem success_uniform {X Y I Pub PA PB : Type} [Fintype X] [Fintype Y] [Fintype Pub]
    [Fintype PA] [Fintype PB] [Nonempty Pub] [Nonempty PA] [Nonempty PB] {D : ℕ}
    (σ : SearchProtocol X Y I D Pub PA PB) (h1 : σ.pub = ProbDist.uniform)
    (h2 : σ.privA = ProbDist.uniform) (h3 : σ.privB = ProbDist.uniform)
    (η : ProbDist (X × Y)) (V : X → Y → Finset I) :
    σ.success η V = ∑ xy : X × Y, η.pmf xy * mean (fun a => mean (fun b => mean (fun r =>
      indProp (σ.Succeeds V (r, a, b) xy.1 xy.2)))) := by
  unfold SearchProtocol.success
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xy _ => ?_
  let φ : Pub × PA × PB → ℝ := fun c => indProp (σ.Succeeds V c xy.1 xy.2)
  have hcoin (c : Pub × PA × PB) : (η.prod σ.coins).pmf (xy, c) =
      η.pmf xy * (Fintype.card (Pub × PA × PB) : ℝ)⁻¹ := by
    simp only [Protocol.coins, h1, h2, h3, ProbDist.prod, ProbDist.uniform, one_div,
      Fintype.card_prod, Nat.cast_mul, mul_inv]
  have h4 : (∑ c : Pub × PA × PB, (η.prod σ.coins).pmf (xy, c) * φ c) = η.pmf xy * mean φ := by
    simp only [hcoin, mul_assoc, ← Finset.mul_sum, mean, div_eq_inv_mul]
  refine h4.trans (congrArg (η.pmf xy * ·) ?_)
  have h5 : mean φ = mean (fun r => mean (fun a => mean (fun b => φ (r, a, b)))) := by
    rw [mean_prod_type]
    refine congrArg mean (funext fun r => ?_)
    rw [mean_prod_type]
  rw [h5, mean_comm]
  exact congrArg mean (funext fun a => mean_comm _)

section Construction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [LinearOrder n]
variable {X Y : Type} [Fintype X] [Fintype Y] {D : ℕ}

/-- Length of the digest, `4H + 2` with `H = (q+2)(D+16)`. -/
abbrev digestLen (ι : Type) [Fintype ι] (D : ℕ) : ℕ := 4 * ((Fintype.card ι + 2) * (D + 16)) + 2

/-- Public coins: the sender, the slot and the hash function. -/
abbrev LiftCoins (n ι : Type) [Fintype ι] (D : ℕ) : Type :=
  Bool × Fin (D + 16) × (n → Hist (digestLen ι D))

/-- The bits exchanged after the simulated predictor. -/
def lastBits {K : ℕ} (T : Hist (D + K)) : Hist K := fun j => T (Fin.natAdd D j)

/-- The search protocol: simulate the predictor on private uniform tables, then let the sender hash
a random fixed coordinate of its slice, which the receiver decodes in its heavy list. -/
def liftProtocol (τ : DetProtocol (X × Table n ι) (Y × Table n ι) D) (i₀ : n) :
    SearchProtocol X Y n (D + digestLen ι D) (LiftCoins n ι D) (Table n ι) (Table n ι) where
  pub := ProbDist.uniform
  privA := ProbDist.uniform
  privB := ProbDist.uniform
  owner r t T := if t < D then τ.owner t T else r.1
  alice r U x t T := if h : t < D then τ.alice (x, U) t T else
    msgBit (r.2.2 (guess i₀ (sliceA τ x (takeBits T D (not_lt.mp h)) U) r.2.1)) (t - D)
  bob r W y t T := if h : t < D then τ.bob (y, W) t T else
    msgBit (r.2.2 (guess i₀ (sliceB τ y (takeBits T D (not_lt.mp h)) W) r.2.1)) (t - D)
  outA r U x T :=
    let P := sliceA τ x (takeBits T D (Nat.le_add_right _ _)) U
    if r.1 then guess i₀ P r.2.1
      else decodeIn i₀ (P.map (Slice.heavy (D + 16))) r.2.2 (lastBits T)
  outB r W y T :=
    let Q := sliceB τ y (takeBits T D (Nat.le_add_right _ _)) W
    if r.1 then decodeIn i₀ (Q.map (Slice.heavy (D + 16))) r.2.2 (lastBits T)
      else guess i₀ Q r.2.1

variable (τ : DetProtocol (X × Table n ι) (Y × Table n ι) D) (i₀ : n)

theorem lift_run_prefix (r : LiftCoins n ι D) (U W : Table n ι) (x : X) (y : Y) :
    (liftProtocol τ i₀).run (r, U, W) x y D = τ.run (x, U) (y, W) := by
  refine histRun_congr fun t ht T => ?_
  simp only [Protocol.next, liftProtocol, DetProtocol.next, ht, ↓reduceIte, ↓reduceDIte]

/-- The digest sent after the simulation. -/
theorem lift_run_last (r : LiftCoins n ι D) (U W : Table n ι) (x : X) (y : Y) :
    lastBits ((liftProtocol τ i₀).run (r, U, W) x y (D + digestLen ι D)) =
      r.2.2 (guess i₀ (if r.1 then sliceA τ x (τ.run (x, U) (y, W)) U
        else sliceB τ y (τ.run (x, U) (y, W)) W) r.2.1) := by
  funext j
  have hlt : D + j.1 < D + digestLen ι D := by omega
  have h1 : lastBits ((liftProtocol τ i₀).run (r, U, W) x y (D + digestLen ι D)) j =
      (liftProtocol τ i₀).next (r, U, W) x y (D + j.1)
        ((liftProtocol τ i₀).run (r, U, W) x y (D + j.1)) := histRun_apply _ hlt
  have hnot : ¬ D + j.1 < D := by omega
  have h2 : takeBits ((liftProtocol τ i₀).run (r, U, W) x y (D + j.1)) D (Nat.le_add_right _ _) =
      τ.run (x, U) (y, W) := by
    rw [Protocol.run_take, lift_run_prefix]
  rw [h1]
  have hm (m : Hist (digestLen ι D)) : msgBit m (D + j.1 - D) = m j := by
    simp [msgBit]
  generalize (liftProtocol τ i₀).run (r, U, W) x y (D + j.1) = T' at h2 ⊢
  by_cases hr : r.1 = true
  · simp only [Protocol.next, liftProtocol, hnot, ↓reduceIte, ↓reduceDIte, hr, h2, hm]
  · simp only [Protocol.next, liftProtocol, hnot, ↓reduceIte, ↓reduceDIte, hr,
      Bool.false_eq_true, h2, hm]

theorem liftProtocol_outA (r : LiftCoins n ι D) (U W : Table n ι) (x : X) (y : Y) :
    (liftProtocol τ i₀).outA r U x ((liftProtocol τ i₀).run (r, U, W) x y (D + digestLen ι D)) =
      if r.1 then guess i₀ (sliceA τ x (τ.run (x, U) (y, W)) U) r.2.1
        else decodeIn i₀ ((sliceA τ x (τ.run (x, U) (y, W)) U).map (Slice.heavy (D + 16))) r.2.2
          (r.2.2 (guess i₀ (if r.1 then sliceA τ x (τ.run (x, U) (y, W)) U
            else sliceB τ y (τ.run (x, U) (y, W)) W) r.2.1)) := by
  rw [← lift_run_last τ i₀ r U W x y, ← lift_run_prefix τ i₀ r U W x y,
    ← Protocol.run_take _ _ x y (Nat.le_add_right D (digestLen ι D))]
  rfl

theorem liftProtocol_outB (r : LiftCoins n ι D) (U W : Table n ι) (x : X) (y : Y) :
    (liftProtocol τ i₀).outB r W y ((liftProtocol τ i₀).run (r, U, W) x y (D + digestLen ι D)) =
      if r.1 then decodeIn i₀ ((sliceB τ y (τ.run (x, U) (y, W)) W).map (Slice.heavy (D + 16)))
          r.2.2 (r.2.2 (guess i₀ (if r.1 then sliceA τ x (τ.run (x, U) (y, W)) U
            else sliceB τ y (τ.run (x, U) (y, W)) W) r.2.1))
        else guess i₀ (sliceB τ y (τ.run (x, U) (y, W)) W) r.2.1 := by
  rw [← lift_run_last τ i₀ r U W x y, ← lift_run_prefix τ i₀ r U W x y,
    ← Protocol.run_take _ _ x y (Nat.le_add_right D (digestLen ι D))]
  rfl

/-- Both parties output a common valid index. -/
def LiftWins (V : X → Y → Finset n) (r : LiftCoins n ι D) (x : X) (y : Y) (U W : Table n ι) :
    Prop :=
  (liftProtocol τ i₀).Succeeds V (r, U, W) x y

theorem guess_eq {Ω : Type*} (P : Slice n Ω) {i : n} (hi : i ∈ P.J) :
    ∃ s, s < P.J.card ∧ guess i₀ (some P) s = i := by
  have h : i ∈ Set.range (P.J.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨s, hs⟩ := h
  exact ⟨s, s.2, by simp only [guess, s.2, ↓reduceDIte]; exact hs⟩

/-- On a hit, a correct sender and slot and a collision-free hash give a common valid output. -/
theorem lift_wins_of_hit (V : X → Y → Finset n) (x : X) (y : Y) (U W : Table n ι)
    (hq : 2 ≤ Fintype.card ι) (hhit : RunHit τ V x y U W) :
    ∃ (c : Bool) (s : Fin (D + 16)) (R : Finset n) (i : n),
      R.card < 2 ^ (4 * ((Fintype.card ι + 2) * (D + 16))) ∧
      ∀ h : n → Hist (digestLen ι D), (∀ j ∈ R, j ≠ i → h j ≠ h i) →
        LiftWins τ i₀ V (c, s, h) x y U W := by
  obtain ⟨P, Q, hP, hQ, i, hi⟩ := hhit
  obtain ⟨hiV, hi⟩ := Finset.mem_inter.mp hi
  have hPg := (sliceAt_some hP).1
  have hQg := (sliceAt_some hQ).1
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨hiJ, hiR⟩ := Finset.mem_inter.mp hi
    obtain ⟨s, hs, hsi⟩ := guess_eq i₀ P hiJ
    refine ⟨true, ⟨s, hs.trans_le hPg.card_le⟩, Q.heavy (D + 16), i, heavy_card_lt hq hQg,
      fun h hno => ?_⟩
    unfold LiftWins SearchProtocol.Succeeds
    rw [liftProtocol_outA, liftProtocol_outB]
    simp only [↓reduceIte, hP, hQ, hsi, Option.map_some, decodeIn_eq i₀ _ h hiR hno, hiV,
      and_self]
  · obtain ⟨hiJ, hiR⟩ := Finset.mem_inter.mp hi
    obtain ⟨s, hs, hsi⟩ := guess_eq i₀ Q hiJ
    refine ⟨false, ⟨s, hs.trans_le hQg.card_le⟩, P.heavy (D + 16), i, heavy_card_lt hq hPg,
      fun h hno => ?_⟩
    unfold LiftWins SearchProtocol.Succeeds
    rw [liftProtocol_outA, liftProtocol_outB]
    simp only [Bool.false_eq_true, ↓reduceIte, hP, hQ, hsi, Option.map_some,
      decodeIn_eq i₀ _ h hiR hno, hiV, and_self]

/-- Conditional success probability of the public coins on a hit. -/
theorem lift_coin_success (V : X → Y → Finset n) (x : X) (y : Y) (U W : Table n ι)
    (hq : 2 ≤ Fintype.card ι) (hhit : RunHit τ V x y U W) :
    3 / (8 * ((D + 16 : ℕ) : ℝ)) ≤ mean (fun r : LiftCoins n ι D =>
      indProp (LiftWins τ i₀ V r x y U W)) := by
  classical
  obtain ⟨c, s, R, i, hR, hwin⟩ := lift_wins_of_hit τ i₀ V x y U W hq hhit
  let G : (n → Hist (digestLen ι D)) → ℝ := fun h =>
    if ∀ j ∈ R, j ≠ i → h j ≠ h i then 1 else 0
  have h1 : mean (fun r : LiftCoins n ι D => (if r.1 = c then (1 : ℝ) else 0) *
      ((if r.2.1 = s then (1 : ℝ) else 0) * G r.2.2)) ≤
      mean (fun r : LiftCoins n ι D => indProp (LiftWins τ i₀ V r x y U W)) := by
    refine mean_mono fun r => ?_
    have hnn := indProp_nonneg (LiftWins τ i₀ V r x y U W)
    obtain ⟨c', s', h⟩ := r
    simp only [G]
    by_cases hc : c' = c
    · by_cases hs : s' = s
      · by_cases hno : ∀ j ∈ R, j ≠ i → h j ≠ h i
        · subst hc
          subst hs
          rw [indProp_of (hwin h hno), ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hno]
          norm_num
        · rw [ite_eq_right hno, mul_zero, mul_zero]
          exact hnn
      · rw [ite_eq_right hs, zero_mul, mul_zero]
        exact hnn
    · rw [ite_eq_right hc, zero_mul]
      exact hnn
  refine le_trans ?_ h1
  have h2 : mean (fun r : LiftCoins n ι D => (if r.1 = c then (1 : ℝ) else 0) *
      ((if r.2.1 = s then (1 : ℝ) else 0) * G r.2.2)) =
      1 / 2 * (1 / ((D + 16 : ℕ) : ℝ) * mean G) := by
    rw [mean_triple (fun a => if a = c then (1 : ℝ) else 0)
      (fun b => if b = s then (1 : ℝ) else 0) G]
    congr 1
    · simp [mean]
    · congr 1
      simp [mean]
  rw [h2]
  have h3 : 3 / 4 ≤ mean G := by
    refine no_collision_prob R i ?_
    rw [digestLen, pow_add]
    omega
  have hB : (0 : ℝ) < ((D + 16 : ℕ) : ℝ) := by positivity
  calc 3 / (8 * ((D + 16 : ℕ) : ℝ)) = 1 / 2 * (1 / ((D + 16 : ℕ) : ℝ) * (3 / 4)) := by
        field_simp
        norm_num
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The success probability averages the coins, the tables and the original input. -/
theorem lift_success_eq (η : ProbDist (X × Y)) (V : X → Y → Finset n) [Nonempty n] :
    (liftProtocol τ i₀).success η V = ∑ xy : X × Y, η.pmf xy *
      nullMean (fun U W => mean (fun r : LiftCoins n ι D =>
        (indProp (LiftWins τ i₀ V r xy.1 xy.2 U W)))) :=
  success_uniform (liftProtocol τ i₀) rfl rfl rfl η V

end Construction

/-- Theorem 1 for a fixed level constant and gadget index type. -/
theorem lift_of_level {C₀ : ℝ} (hC₀ : 0 < C₀) (hlevel : LevelConstant C₀)
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [LinearOrder n]
    {X Y : Type} [Fintype X] [Fintype Y] (V : X → Y → Finset n) (hV : ∀ x y, (V x y).Nonempty)
    (η : ProbDist (X × Y)) (D : ℕ) (hq : 2 ≤ Fintype.card ι)
    (hspec : 64 * C₀ * ((D + 16 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2))
    (hpred : HasBoolProtocol (plantedLaw (ι := ι) η V) (liftedFunction V hV) D (1 / 3)) :
    ∃ σ : SearchProtocol X Y n (D + digestLen ι D) (LiftCoins n ι D) (Table n ι) (Table n ι),
      3 / (32 * ((D + 16 : ℕ) : ℝ)) < σ.success η V := by
  classical
  obtain ⟨Pub, PA, PB, _, _, _, π, hπ⟩ := hpred
  obtain ⟨c, hc⟩ := π.exists_coins _ _ _ hπ
  let τ : DetProtocol (X × Table n ι) (Y × Table n ι) D :=
    { owner := π.owner c.1
      alice := fun x => π.alice c.1 c.2.1 x
      bob := fun y => π.bob c.1 c.2.2 y
      out := π.out c.1 }
  obtain ⟨xy₀⟩ : Nonempty (X × Y) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := η.sum_one
    simp at this
  let i₀ := (hV xy₀.1 xy₀.2).choose
  have : Nonempty n := ⟨i₀⟩
  refine ⟨liftProtocol τ i₀, ?_⟩
  have hhit := hit_gt τ hC₀ hlevel hq hspec η V hV hc
  have hB : (0 : ℝ) < ((D + 16 : ℕ) : ℝ) := by positivity
  rw [lift_success_eq]
  have h1 : (∑ xy : X × Y, η.pmf xy * nullProb (RunHit τ V xy.1 xy.2)) *
      (3 / (8 * ((D + 16 : ℕ) : ℝ))) ≤ ∑ xy : X × Y, η.pmf xy *
        nullMean (fun U W => mean (fun r : LiftCoins n ι D =>
          indProp (LiftWins τ i₀ V r xy.1 xy.2 U W))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun xy _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (η.nonneg xy)
    unfold nullProb nullMean
    simp only [← mean_mul_right]
    refine mean_mono fun U => mean_mono fun W => ?_
    by_cases h : RunHit τ V xy.1 xy.2 U W
    · rw [ite_eq_left h, one_mul]
      exact lift_coin_success τ i₀ V xy.1 xy.2 U W hq h
    · rw [ite_eq_right h, zero_mul]
      exact mean_nonneg fun r => indProp_nonneg _
  refine lt_of_lt_of_le ?_ h1
  calc 3 / (32 * ((D + 16 : ℕ) : ℝ)) = 1 / 4 * (3 / (8 * ((D + 16 : ℕ) : ℝ))) := by
        field_simp
        norm_num
    _ < _ := mul_lt_mul_of_pos_right hhit (by positivity)

/-- Theorem 1 (given the cited level inequality): the `n`-independent distributional
search-to-Boolean lift. A length-`D` protocol computing the lifted total Boolean function with
error at most `1/3` under the planted law gives a search protocol with local outputs, length
`D + 4H + 2` and success probability more than `3/(32B)`, where `B = D+16` and `H = (q+2)B`. -/
theorem search_to_boolean_lift (hKLM : GlobalLevelInequality) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (X Y n : Type) [Fintype X] [Fintype Y] [Fintype n] [LinearOrder n]
        (V : X → Y → Finset n) (hV : ∀ x y, (V x y).Nonempty) (η : ProbDist (X × Y)) (q D : ℕ),
        2 ≤ q → 64 * C₀ * ((D + 16 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) →
        HasBoolProtocol (plantedLaw (ι := Fin q) η V) (liftedFunction V hV) D (1 / 3) →
        ∃ (Pub PA PB : Type) (_ : Fintype Pub) (_ : Fintype PA) (_ : Fintype PB)
          (σ : SearchProtocol X Y n (D + 4 * ((q + 2) * (D + 16)) + 2) Pub PA PB),
          3 / (32 * ((D + 16 : ℕ) : ℝ)) < σ.success η V := by
  obtain ⟨C₀, hC₀, hlevel⟩ := level_mass_bound hKLM
  refine ⟨C₀, hC₀, fun X Y n _ _ _ _ V hV η q D hq hspec hpred => ?_⟩
  have h := lift_of_level hC₀ hlevel V hV η D (ι := Fin q) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) hpred
  obtain ⟨σ, hσ⟩ := h
  have hlen : D + digestLen (Fin q) D = D + 4 * ((q + 2) * (D + 16)) + 2 := by
    rw [digestLen, Fintype.card_fin, add_assoc]
  rw [← hlen]
  exact ⟨_, _, _, _, _, _, σ, hσ⟩

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation

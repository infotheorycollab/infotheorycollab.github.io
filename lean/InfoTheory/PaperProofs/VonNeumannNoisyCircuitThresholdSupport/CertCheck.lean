import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CertSym

/-!
# Rational Certificate Checkers

Decidable predicates over `ℚ` whose truth (established by kernel evaluation) yields the subset
mutual-information inequalities used by the peeling engine.

* `CopCert.ok`: a dual variance decomposition together with a Gram factor `B`, such that
  `M - B Bᵀ` is diagonally dominant with respect to its negative off-diagonal part.
* `JenCert.ok`: the three-quadratic criterion for nested chains.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Integer codes for inputs and coordinate subsets -/

/-- The input tuple with code `i`. -/
def vecOf (K : ℕ) (i : Fin (2 ^ K)) : Fin K → Bool := fun j => i.val.testBit j.val

lemma vecOf_injective (K : ℕ) : Function.Injective (vecOf K) := by
  intro i i' h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < K
  · exact congrFun h ⟨j, hj⟩
  · have hle : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)
    rw [Nat.testBit_lt_two_pow (i.2.trans_le hle), Nat.testBit_lt_two_pow (i'.2.trans_le hle)]

/-- Codes and input tuples correspond bijectively. -/
noncomputable def vecEquiv (K : ℕ) : Fin (2 ^ K) ≃ (Fin K → Bool) :=
  Equiv.ofBijective (vecOf K)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨vecOf_injective K, by simp⟩)

lemma vecEquiv_apply (K : ℕ) (i : Fin (2 ^ K)) : vecEquiv K i = vecOf K i := rfl

/-- The coordinate subset with code `m`. -/
def setOf (K : ℕ) (m : Fin (2 ^ K)) : Finset (Fin K) :=
  Finset.univ.filter (fun j => m.val.testBit j.val = true)

lemma setOf_injective (K : ℕ) : Function.Injective (setOf K) := by
  intro m m' h
  apply vecOf_injective K
  funext j
  have := Finset.ext_iff.mp h j
  simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact Bool.eq_iff_iff.mpr this

/-- Codes and coordinate subsets correspond bijectively. -/
noncomputable def setEquiv (K : ℕ) : Fin (2 ^ K) ≃ Finset (Fin K) :=
  Equiv.ofBijective (setOf K)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨setOf_injective K, by simp⟩)

lemma setEquiv_apply (K : ℕ) (m : Fin (2 ^ K)) : setEquiv K m = setOf K m := rfl

/-- List lookup with default `0`. -/
def lk (l : List ℚ) (i : ℕ) : ℚ := l.getD i 0

/-- Double list lookup with default `0`. -/
def lk2 (l : List (List ℚ)) (i j : ℕ) : ℚ := (l.getD i []).getD j 0

/-! ## Copositive certificates -/

/-- A matrix that dominates a Gram matrix up to a diagonally dominant remainder is copositive. -/
lemma isCopositive_of_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (M : ι → ι → ℝ)
    (hsymm : ∀ i j, M i j = M j i) (B : ι → κ → ℝ)
    (h : ∀ i, 0 ≤ (M i i - ∑ k, B i k * B i k) +
      ∑ j, if j = i then 0 else min 0 (M i j - ∑ k, B i k * B j k)) : IsCopositive M := by
  intro q hq
  set R : ι → ι → ℝ := fun i j => M i j - ∑ k, B i k * B j k with hR
  have hRs : ∀ i j, R i j = R j i := by
    intro i j; simp only [hR]; rw [hsymm i j]
    congr 1; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  set T : ι → ι → ℝ := fun i j => if j = i then 0 else min 0 (R i j) with hT
  have hTs : ∀ i j, T i j = T j i := by
    intro i j; simp only [hT]
    by_cases hij : j = i
    · subst hij; rfl
    · rw [if_neg hij, if_neg (Ne.symm hij), hRs i j]
  have hT0 : ∀ i j, T i j ≤ 0 := by
    intro i j; simp only [hT]; split_ifs; exacts [le_rfl, min_le_left _ _]
  have hgram : 0 ≤ ∑ i, ∑ j, q i * (∑ k, B i k * B j k) * q j := by
    have : ∑ i, ∑ j, q i * (∑ k, B i k * B j k) * q j = ∑ k, (∑ i, q i * B i k) ^ 2 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      have : ∀ i, ∑ j, ∑ k, q i * (B i k * B j k) * q j = ∑ k, ∑ j, q i * (B i k * B j k) * q j :=
        fun i => Finset.sum_comm
      simp_rw [this]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [this]; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hentry : ∀ i j, q i * (∑ k, B i k * B j k) * q j +
      ((if j = i then R i i * q i ^ 2 else 0) + T i j * ((q i ^ 2 + q j ^ 2) / 2)) ≤
      q i * M i j * q j := by
    intro i j
    have hM : M i j = (∑ k, B i k * B j k) + R i j := by simp only [hR]; ring
    rw [hM]
    by_cases hij : j = i
    · subst hij; simp only [hT, ↓reduceIte]; nlinarith
    · have h1 : T i j ≤ R i j := by simp only [hT, if_neg hij]; exact min_le_right _ _
      have h2 : 0 ≤ q i * q j := mul_nonneg (hq i) (hq j)
      have h3 : q i * q j ≤ (q i ^ 2 + q j ^ 2) / 2 := by nlinarith [sq_nonneg (q i - q j)]
      have h4 := mul_le_mul_of_nonneg_right h1 h2
      have h5 := mul_le_mul_of_nonpos_left h3 (hT0 i j)
      rw [if_neg hij]; nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hentry i j))
  have hdd : 0 ≤ ∑ i, ∑ j, ((if j = i then R i i * q i ^ 2 else 0) +
      T i j * ((q i ^ 2 + q j ^ 2) / 2)) := by
    have h1 : ∑ i, ∑ j, T i j * ((q i ^ 2 + q j ^ 2) / 2) = ∑ i, ∑ j, T i j * q i ^ 2 := by
      have e1 : ∀ i j, T i j * ((q i ^ 2 + q j ^ 2) / 2) = T i j * q i ^ 2 / 2 + T i j * q j ^ 2 / 2 :=
        fun i j => by ring
      simp_rw [e1, Finset.sum_add_distrib]
      have e2 : ∑ i, ∑ j, T i j * q j ^ 2 / 2 = ∑ i, ∑ j, T i j * q i ^ 2 / 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; rw [hTs]
      rw [e2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [Finset.sum_add_distrib]
    rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonneg; intro i _
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_nonneg (h i) (sq_nonneg _)
  simp_rw [Finset.sum_add_distrib] at hsum hdd
  have hcomm : ∑ u, ∑ v, q u * q v * M u v = ∑ i, ∑ j, q i * M i j * q j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hcomm]
  linarith

/-- Copositive certificate data, indexed by subset and input codes. -/
structure CopCert where
  /-- Subset coefficients. -/
  α : List ℚ
  /-- Constant of the dual decomposition. -/
  c₀ : ℚ
  /-- Components `w_S(u_S)`, looked up at the code of `u` masked by the code of `S`. -/
  w : List (List ℚ)
  /-- Gram factor. -/
  B : List (List ℚ)

/-- Remainder `M - B Bᵀ`. -/
def CopCert.R (c : CopCert) (K : ℕ) (p : List ℚ) (i j : ℕ) : ℚ :=
  ((lk p i + lk p j) / 2 - lk p i * lk p j -
    1 / 2 * ∑ m : Fin (2 ^ K), (lk2 c.w m (i &&& m) - lk2 c.w m (j &&& m)) ^ 2 / lk c.α m) -
    ∑ k : Fin (2 ^ K), lk2 c.B i k * lk2 c.B j k

/-- Validity of a copositive certificate for the output probabilities `p`. -/
def CopCert.ok (c : CopCert) (K : ℕ) (p : List ℚ) : Prop :=
  (∀ m : Fin (2 ^ K), 0 ≤ lk c.α m) ∧
  (∀ m : Fin (2 ^ K), lk c.α m = 0 → ∀ i : Fin (2 ^ K), lk2 c.w m (i.1 &&& m.1) = 0) ∧
  (∀ i : Fin (2 ^ K), ∑ m : Fin (2 ^ K), lk2 c.w m (i.1 &&& m.1) = lk p i + c.c₀) ∧
  ∀ i : Fin (2 ^ K), 0 ≤ c.R K p i i + ∑ j : Fin (2 ^ K), if j = i then 0 else min 0 (c.R K p i j)

instance (c : CopCert) (K : ℕ) (p : List ℚ) : Decidable (c.ok K p) := by
  unfold CopCert.ok; infer_instance

/-- Subset coefficients as a function of the subset. -/
noncomputable def codeα (K : ℕ) (α : List ℚ) (S : Finset (Fin K)) : ℝ :=
  ((lk α ((setEquiv K).symm S) : ℚ) : ℝ)

lemma codeα_setOf (K : ℕ) (α : List ℚ) (m : Fin (2 ^ K)) :
    codeα K α (setOf K m) = ((lk α m : ℚ) : ℝ) := by
  unfold codeα; rw [← setEquiv_apply, Equiv.symm_apply_apply]

/-- Extension of a partial assignment by `false`. -/
def extZero {K : ℕ} (A : Finset (Fin K)) (r : (j : A) → Bool) : Fin K → Bool :=
  fun j => if h : j ∈ A then r ⟨j, h⟩ else false

lemma code_extZero {K : ℕ} (m i : Fin (2 ^ K)) :
    ((vecEquiv K).symm (extZero (setOf K m)
      (restrictTuple (U := fun _ : Fin K => Bool) (setOf K m) (vecOf K i)))).1 = i.1 &&& m.1 := by
  have hlt : i.1 &&& m.1 < 2 ^ K := lt_of_le_of_lt Nat.and_le_left i.2
  have : (vecEquiv K).symm (extZero (setOf K m)
      (restrictTuple (U := fun _ : Fin K => Bool) (setOf K m) (vecOf K i))) = ⟨i.1 &&& m.1, hlt⟩ := by
    rw [Equiv.symm_apply_eq, vecEquiv_apply]
    funext j
    simp only [extZero, restrictTuple, vecOf, setOf, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.testBit_and]
    by_cases h : m.1.testBit j.1 = true <;> simp [h]
  rw [this]

lemma familySdpi_of_global {K : ℕ} {T : Channel (Fin K → Bool) Bool} {F : Finset (Finset (Fin K))}
    {α : Finset (Fin K) → ℝ} (h : GlobalMiIneq T F α) (h0 : ∀ S, S ∉ F → α S = 0) :
    FamilySdpi T α (fun S => restrictTuple (U := fun _ : Fin K => Bool) S) := by
  intro X _ Q
  refine (h X Q).trans (le_of_eq ?_)
  apply Finset.sum_subset (Finset.subset_univ _)
  intro S _ hS
  rw [h0 S hS, zero_mul]

/-- **Soundness of copositive certificates.** -/
theorem CopCert.sound {c : CopCert} {K : ℕ} {p : List ℚ} (h : c.ok K p)
    (T : Channel (Fin K → Bool) Bool)
    (hT : ∀ i : Fin (2 ^ K), (T (vecOf K i)).pmf true = ((lk p i : ℚ) : ℝ)) :
    FamilySdpi T (codeα K c.α) (fun S => restrictTuple (U := fun _ : Fin K => Bool) S) := by
  obtain ⟨h0, hz, hdec, hdd⟩ := h
  set F : Finset (Finset (Fin K)) := Finset.univ.filter (fun S => codeα K c.α S ≠ 0) with hF
  let w : (A : Finset (Fin K)) → ((j : A) → Bool) → ℝ := fun A r =>
    ((lk2 c.w ((setEquiv K).symm A) ((vecEquiv K).symm (extZero A r)) : ℚ) : ℝ)
  have hw : ∀ m i : Fin (2 ^ K), w (setOf K m) (restrictTuple (U := fun _ : Fin K => Bool)
      (setOf K m) (vecOf K i)) = ((lk2 c.w m (i.1 &&& m.1) : ℚ) : ℝ) := by
    intro m i
    simp only [w]
    rw [code_extZero, ← setEquiv_apply, Equiv.symm_apply_apply]
  have hα0 : ∀ S, 0 ≤ codeα K c.α S := fun S => by unfold codeα; exact_mod_cast h0 _
  have hsumF : ∀ g : Finset (Fin K) → ℝ, (∀ S, codeα K c.α S = 0 → g S = 0) →
      ∑ S ∈ F, g S = ∑ m : Fin (2 ^ K), g (setOf K m) := by
    intro g hg
    refine Eq.trans ?_ ((setEquiv K).sum_comp g).symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun S _ hS => hg S ?_)
    simpa [hF] using hS
  apply familySdpi_of_global (F := F)
  · refine copositive_kl_sdpi (U := fun _ : Fin K => Bool) T F (codeα K c.α)
      (fun A hA => lt_of_le_of_ne (hα0 A) (Ne.symm (Finset.mem_filter.mp hA).2)) w (c.c₀ : ℝ) ?_ ?_
    · intro u
      obtain ⟨i, rfl⟩ := (vecEquiv K).surjective u
      rw [vecEquiv_apply, hT, hsumF (fun A => w A (restrictTuple A (vecOf K i)))]
      · simp_rw [hw]; exact_mod_cast hdec i
      · intro S hS
        obtain ⟨m, rfl⟩ := (setEquiv K).surjective S
        rw [setEquiv_apply] at hS ⊢
        rw [codeα_setOf] at hS
        rw [hw, hz m (by exact_mod_cast hS) i]; simp
    · have hM : ∀ i j : Fin (2 ^ K), coposMatrix (U := fun _ : Fin K => Bool)
          (fun u => (T u).pmf true) F (codeα K c.α) w (vecOf K i) (vecOf K j) -
          ∑ k : Fin (2 ^ K), ((lk2 c.B i k : ℚ) : ℝ) * ((lk2 c.B j k : ℚ) : ℝ) =
          ((c.R K p i j : ℚ) : ℝ) := by
        intro i j
        unfold coposMatrix CopCert.R
        dsimp only
        rw [hT, hT, hsumF (fun A => (w A (restrictTuple A (vecOf K i)) -
          w A (restrictTuple A (vecOf K j))) ^ 2 / codeα K c.α A) (fun S hS => by rw [hS, div_zero])]
        simp_rw [hw, codeα_setOf]
        push_cast; rfl
      have hcop : IsCopositive (fun i j : Fin (2 ^ K) => coposMatrix (U := fun _ : Fin K => Bool)
          (fun u => (T u).pmf true) F (codeα K c.α) w (vecOf K i) (vecOf K j)) := by
        refine isCopositive_of_gram _ ?_
          (fun (i k : Fin (2 ^ K)) => ((lk2 c.B i k : ℚ) : ℝ)) ?_
        rotate_left
        · intro i
          simp_rw [hM]
          have := hdd i
          have hc : ((0 : ℚ) : ℝ) ≤ ((c.R K p i i + ∑ j : Fin (2 ^ K),
              if j = i then 0 else min 0 (c.R K p i j) : ℚ) : ℝ) := by exact_mod_cast this
          refine le_trans (le_of_eq (by simp)) (hc.trans (le_of_eq ?_))
          rw [Rat.cast_add, Rat.cast_sum]
          congr 1
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> simp
        · intro i j
          unfold coposMatrix
          have : ∀ A, (w A (restrictTuple A (vecOf K i)) - w A (restrictTuple A (vecOf K j))) ^ 2 =
              (w A (restrictTuple A (vecOf K j)) - w A (restrictTuple A (vecOf K i))) ^ 2 :=
            fun A => by ring
          simp_rw [this]; ring
      intro q hq
      have h1 := hcop (fun i => q (vecOf K i)) (fun i => hq _)
      refine h1.trans (le_of_eq ?_)
      rw [← (vecEquiv K).sum_comp]
      apply Finset.sum_congr rfl; intro i _
      rw [← (vecEquiv K).sum_comp]
      rfl
  · intro S hS; simpa [hF] using hS

/-! ## Local gate channels over `ℚ` -/

/-- A rational noise split. -/
noncomputable def ratSplit (d₁ d₂ : ℚ) (h : 0 ≤ d₁ ∧ d₁ ≤ 1 / 2 ∧ 0 ≤ d₂ ∧ d₂ ≤ 1 / 2) : NoiseSplit where
  d₁ := (d₁ : ℝ)
  d₂ := (d₂ : ℝ)
  h10 := by exact_mod_cast h.1
  h11 := by
    have : ((d₁ : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h.2.1
    simpa using this
  h20 := by exact_mod_cast h.2.2.1
  h21 := by
    have : ((d₂ : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h.2.2.2
    simpa using this

/-- Output probability of the effective gate channel, over `ℚ`. -/
def gateP {K : ℕ} (φ : (Fin K → Bool) → Bool) (F : Finset (Fin K)) (d₁ d₂ : ℚ) (u : Fin K → Bool) :
    ℚ :=
  ∑ e : Fin (2 ^ K),
    (∏ j : Fin K, if j ∈ F then (if vecOf K e j then d₂ else 1 - d₂) else
      (if vecOf K e j then 0 else 1)) *
    (if φ (fun j => xor (u j) (vecOf K e j)) then 1 - d₁ else d₁)

lemma gateP_cast {K : ℕ} (φ : (Fin K → Bool) → Bool) (F : Finset (Fin K)) (d₁ d₂ : ℚ)
    (h10 : 0 ≤ (d₁ : ℝ)) (h11 : (d₁ : ℝ) ≤ 1) (h20 : 0 ≤ (d₂ : ℝ)) (h21 : (d₂ : ℝ) ≤ 1)
    (u : Fin K → Bool) :
    (effectiveGateChannel φ F (d₁ : ℝ) (d₂ : ℝ) h10 h11 h20 h21 u).pmf true =
      ((gateP φ F d₁ d₂ u : ℚ) : ℝ) := by
  simp only [effectiveGateChannel, ProbDist.bernoulli, ↓reduceIte, gateP]
  rw [← (vecEquiv K).sum_comp, Rat.cast_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [vecEquiv_apply, Rat.cast_mul, Rat.cast_prod]
  congr 1
  · apply Finset.prod_congr rfl; intro j _
    split_ifs <;> simp
  · split_ifs <;> simp

/-- Validity of a copositive certificate as a local certificate for the gate `φ`. -/
def CopCert.gateOk (c : CopCert) {K : ℕ} (φ : (Fin K → Bool) → Bool) (F : Finset (Fin K))
    (d₁ d₂ : ℚ) (p : List ℚ) (γ : ℚ) : Prop :=
  (∀ i : Fin (2 ^ K), gateP φ F d₁ d₂ (vecOf K i) = lk p i) ∧ c.ok K p ∧
  ∑ m : Fin (2 ^ K), lk c.α m ≤ 1 ∧
  ∑ m : Fin (2 ^ K), lk c.α m * (((setOf K m ∩ F).card : ℚ) +
    (1 - 2 * d₂) ^ 2 * ((setOf K m \ F).card : ℚ)) ≤ γ

instance (c : CopCert) {K : ℕ} (φ : (Fin K → Bool) → Bool) (F : Finset (Fin K))
    (d₁ d₂ : ℚ) (p : List ℚ) (γ : ℚ) : Decidable (c.gateOk φ F d₁ d₂ p γ) := by
  unfold CopCert.gateOk; infer_instance

lemma localCert_of_codes {K : ℕ} {φ : (Fin K → Bool) → Bool} {F : Finset (Fin K)} {d₁ d₂ : ℚ}
    {h : 0 ≤ d₁ ∧ d₁ ≤ 1 / 2 ∧ 0 ≤ d₂ ∧ d₂ ≤ 1 / 2} {γ : ℚ} {α : List ℚ}
    (h0 : ∀ m : Fin (2 ^ K), 0 ≤ lk α m) (h1 : ∑ m : Fin (2 ^ K), lk α m ≤ 1)
    (h2 : ∑ m : Fin (2 ^ K), lk α m * (((setOf K m ∩ F).card : ℚ) +
      (1 - 2 * d₂) ^ 2 * ((setOf K m \ F).card : ℚ)) ≤ γ)
    (h3 : FamilySdpi (effectiveGateChannel φ F (ratSplit d₁ d₂ h).d₁ (ratSplit d₁ d₂ h).d₂
      (ratSplit d₁ d₂ h).h10 (ratSplit d₁ d₂ h).h11' (ratSplit d₁ d₂ h).h20 (ratSplit d₁ d₂ h).h21')
      (codeα K α) (fun S => restrictTuple (U := fun _ : Fin K => Bool) S)) :
    LocalCert (ratSplit d₁ d₂ h) φ F (γ : ℝ) := by
  refine ⟨codeα K α, fun S => by unfold codeα; exact_mod_cast h0 _, ?_, ?_, h3⟩
  · rw [← (setEquiv K).sum_comp]
    simp_rw [setEquiv_apply, codeα_setOf]
    exact_mod_cast h1
  · rw [← (setEquiv K).sum_comp]
    simp_rw [setEquiv_apply, codeα_setOf]
    have : ((∑ m : Fin (2 ^ K), lk α m * (((setOf K m ∩ F).card : ℚ) +
      (1 - 2 * d₂) ^ 2 * ((setOf K m \ F).card : ℚ)) : ℚ) : ℝ) ≤ (γ : ℝ) := by exact_mod_cast h2
    refine le_trans (le_of_eq ?_) this
    unfold NoiseSplit.η₂ ratSplit
    push_cast; rfl

theorem CopCert.localCert {c : CopCert} {K : ℕ} {φ : (Fin K → Bool) → Bool} {F : Finset (Fin K)}
    {d₁ d₂ : ℚ} (h : 0 ≤ d₁ ∧ d₁ ≤ 1 / 2 ∧ 0 ≤ d₂ ∧ d₂ ≤ 1 / 2) {p : List ℚ} {γ : ℚ}
    (hc : c.gateOk φ F d₁ d₂ p γ) : LocalCert (ratSplit d₁ d₂ h) φ F (γ : ℝ) := by
  obtain ⟨hp, hok, h1, h2⟩ := hc
  refine localCert_of_codes hok.1 h1 h2 (CopCert.sound hok _ (fun i => ?_))
  rw [← hp i]
  exact gateP_cast φ F d₁ d₂ _ _ _ _ _

/-! ## Nested-chain certificates -/

/-- Exact criterion for `A t² + B t + C ≥ 0` on `[L, R]`. -/
def QuadOk (A B C L R : ℚ) : Prop :=
  0 ≤ A * L ^ 2 + B * L + C ∧ 0 ≤ A * R ^ 2 + B * R + C ∧
    (A ≤ 0 ∨ -B ≤ 2 * A * L ∨ 2 * A * R ≤ -B ∨ B ^ 2 ≤ 4 * A * C)

instance (A B C L R : ℚ) : Decidable (QuadOk A B C L R) := by unfold QuadOk; infer_instance

lemma QuadOk.nonneg {A B C L R : ℚ} (h : QuadOk A B C L R) {t : ℝ} (hL : (L : ℝ) ≤ t)
    (hR : t ≤ (R : ℝ)) : 0 ≤ (A : ℝ) * t ^ 2 + (B : ℝ) * t + (C : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : (0 : ℝ) ≤ (A : ℝ) * (L : ℝ) ^ 2 + (B : ℝ) * (L : ℝ) + (C : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ (A : ℝ) * (R : ℝ) ^ 2 + (B : ℝ) * (R : ℝ) + (C : ℝ) := by exact_mod_cast h2
  by_cases hA : A ≤ 0
  · have hA' : (A : ℝ) ≤ 0 := by exact_mod_cast hA
    rcases eq_or_lt_of_le (hL.trans hR) with he | hlt
    · have : t = (L : ℝ) := le_antisymm (hR.trans he.ge) hL
      rw [this]; exact h1'
    · have hpos : 0 < (R : ℝ) - (L : ℝ) := by linarith
      have key : ((R : ℝ) - L) * ((A : ℝ) * t ^ 2 + B * t + C) =
          ((R : ℝ) - t) * ((A : ℝ) * (L : ℝ) ^ 2 + B * L + C) +
          (t - L) * ((A : ℝ) * (R : ℝ) ^ 2 + B * R + C) +
          (-(A : ℝ)) * ((R - L) * ((t - L) * (R - t))) := by ring
      have h5 : 0 ≤ ((R : ℝ) - L) * ((A : ℝ) * t ^ 2 + B * t + C) := by
        rw [key]
        have a1 := mul_nonneg (sub_nonneg.mpr hR) h1'
        have a2 := mul_nonneg (sub_nonneg.mpr hL) h2'
        have a3 := mul_nonneg (neg_nonneg.mpr hA') (mul_nonneg hpos.le
          (mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)))
        linarith
      exact nonneg_of_mul_nonneg_right h5 hpos
  · have hA0 : 0 < A := not_le.mp hA
    have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA0
    rcases h3 with h | h | h | h
    · exact absurd h hA
    · have h' : -(B : ℝ) ≤ 2 * (A : ℝ) * (L : ℝ) := by exact_mod_cast h
      nlinarith [mul_nonneg hA'.le (sq_nonneg (t - L)),
        mul_nonneg (sub_nonneg.mpr hL) (by linarith : (0 : ℝ) ≤ 2 * A * L + B)]
    · have h' : 2 * (A : ℝ) * (R : ℝ) ≤ -(B : ℝ) := by exact_mod_cast h
      nlinarith [mul_nonneg hA'.le (sq_nonneg (t - R)),
        mul_nonneg (sub_nonneg.mpr hR) (by linarith : (0 : ℝ) ≤ -(2 * A * R + B))]
    · have h' : (B : ℝ) ^ 2 ≤ 4 * (A : ℝ) * (C : ℝ) := by exact_mod_cast h
      have h5 : 0 ≤ 4 * (A : ℝ) * ((A : ℝ) * t ^ 2 + B * t + C) := by
        nlinarith [sq_nonneg (2 * (A : ℝ) * t + B)]
      exact nonneg_of_mul_nonneg_right h5 (by linarith)

/-- Nested-chain certificate data. -/
structure JenCert where
  /-- First coordinate of the chain. -/
  a : Fin 3
  /-- Second coordinate of the chain. -/
  b : Fin 3
  /-- Last coordinate of the chain. -/
  c : Fin 3
  /-- Contraction levels. -/
  c₁ : ℚ
  c₂ : ℚ
  c₃ : ℚ
  /-- Quadratics `ψ_0`, `ψ_1`, `Ψ` as coefficient lists `[t², t, 1]`. -/
  ψ0 : List ℚ
  ψ1 : List ℚ
  Ψ : List ℚ

/-- Lower cell endpoint. -/
def JenCert.lo (c : JenCert) (p : (Fin 3 → Bool) → ℚ) (ua ub : Bool) : ℚ :=
  min (p (fun j => if j = c.a then ua else if j = c.b then ub else false))
    (p (fun j => if j = c.a then ua else if j = c.b then ub else true))

/-- Upper cell endpoint. -/
def JenCert.hi (c : JenCert) (p : (Fin 3 → Bool) → ℚ) (ua ub : Bool) : ℚ :=
  max (p (fun j => if j = c.a then ua else if j = c.b then ub else false))
    (p (fun j => if j = c.a then ua else if j = c.b then ub else true))

/-- The quadratic `ψ_{ua}`. -/
def JenCert.ψ (c : JenCert) (ua : Bool) : List ℚ := if ua then c.ψ1 else c.ψ0

/-- Nested weights over `ℚ`. -/
def JenCert.wt (c : JenCert) (A : Finset (Fin 3)) : ℚ :=
  if A = {c.a} then c.c₁ - c.c₂
  else if A = {c.a, c.b} then c.c₂ - c.c₃
  else if A = Finset.univ then c.c₃
  else 0

/-- Validity of a nested-chain certificate for the output probabilities `p`. -/
def JenCert.ok (c : JenCert) (p : (Fin 3 → Bool) → ℚ) : Prop :=
  (c.a ≠ c.b ∧ c.a ≠ c.c ∧ c.b ≠ c.c) ∧ (0 < c.c₃ ∧ c.c₃ ≤ c.c₂ ∧ c.c₂ ≤ c.c₁) ∧
  (∀ u : Fin 3 → Bool, 0 < p u ∧ p u < 1) ∧
  (0 ≤ lk c.ψ0 0 ∧ 0 ≤ lk c.ψ1 0 ∧ 0 ≤ lk c.Ψ 0) ∧
  (∀ ua ub : Bool, QuadOk ((c.c₃⁻¹ - c.c₂⁻¹) - lk (c.ψ ua) 0)
    ((1 - c.lo p ua ub - c.hi p ua ub) / c.c₃ - (c.c₃⁻¹ - c.c₂⁻¹) - lk (c.ψ ua) 1)
    (c.lo p ua ub * c.hi p ua ub / c.c₃ - lk (c.ψ ua) 2) (c.lo p ua ub) (c.hi p ua ub)) ∧
  (∀ ua : Bool, QuadOk (lk (c.ψ ua) 0 + (c.c₂⁻¹ - c.c₁⁻¹) - lk c.Ψ 0)
    (lk (c.ψ ua) 1 - (c.c₂⁻¹ - c.c₁⁻¹) - lk c.Ψ 1) (lk (c.ψ ua) 2 - lk c.Ψ 2)
    (min (c.lo p ua false) (c.lo p ua true)) (max (c.hi p ua false) (c.hi p ua true))) ∧
  QuadOk (lk c.Ψ 0 + (c.c₁⁻¹ - 1)) (lk c.Ψ 1 - (c.c₁⁻¹ - 1)) (lk c.Ψ 2)
    (min (min (c.lo p false false) (c.lo p false true)) (min (c.lo p true false) (c.lo p true true)))
    (max (max (c.hi p false false) (c.hi p false true)) (max (c.hi p true false) (c.hi p true true)))

instance (c : JenCert) (p : (Fin 3 → Bool) → ℚ) : Decidable (c.ok p) := by
  unfold JenCert.ok; infer_instance

/-- **Soundness of nested-chain certificates.** -/
theorem JenCert.sound {c : JenCert} {p : (Fin 3 → Bool) → ℚ} (h : c.ok p)
    (T : Channel (Fin 3 → Bool) Bool) (hT : ∀ u, (T u).pmf true = ((p u : ℚ) : ℝ)) :
    FamilySdpi T (fun S => ((c.wt S : ℚ) : ℝ))
      (fun S => restrictTuple (U := fun _ : Fin 3 => Bool) S) := by
  obtain ⟨⟨hab, hac, hbc⟩, ⟨h3, h2, h1⟩, hp, ⟨q0, q1, qΨ⟩, ha, hb, hc⟩ := h
  have hw : (fun S => ((c.wt S : ℚ) : ℝ)) =
      nestedWeights c.a c.b (c.c₁ : ℝ) (c.c₂ : ℝ) (c.c₃ : ℝ) := by
    funext S; unfold JenCert.wt nestedWeights; split_ifs <;> simp
  rw [hw]
  have hψ0 : ∀ ua, 0 ≤ lk (c.ψ ua) 0 := by intro ua; cases ua <;> simpa [JenCert.ψ]
  apply familySdpi_of_global (F := nestedFamily c.a c.b)
  · refine jensen_quadratic_kl_sdpi T (fun u => by rw [hT]; exact_mod_cast (hp u).1)
      (fun u => by rw [hT]; exact_mod_cast (hp u).2) hab hac hbc (c₁ := (c.c₁ : ℝ))
      (c₂ := (c.c₂ : ℝ)) (c₃ := (c.c₃ : ℝ)) (by exact_mod_cast h3) (by exact_mod_cast h2)
      (by exact_mod_cast h1) (fun ua ub => ((c.lo p ua ub : ℚ) : ℝ))
      (fun ua ub => ((c.hi p ua ub : ℚ) : ℝ)) ?_ ?_
      (fun ua => ⟨((lk (c.ψ ua) 0 : ℚ) : ℝ), ((lk (c.ψ ua) 1 : ℚ) : ℝ), ((lk (c.ψ ua) 2 : ℚ) : ℝ),
        by exact_mod_cast hψ0 ua⟩)
      ⟨((lk c.Ψ 0 : ℚ) : ℝ), ((lk c.Ψ 1 : ℚ) : ℝ), ((lk c.Ψ 2 : ℚ) : ℝ), by exact_mod_cast qΨ⟩
      ?_ ?_ ?_
    · intro ua ub; exact_mod_cast min_le_max
    · intro u
      rw [hT]
      have hu : u = (fun j => if j = c.a then u c.a else if j = c.b then u c.b else u c.c) := by
        funext j
        have : j = c.a ∨ j = c.b ∨ j = c.c := by
          revert hab hac hbc; generalize c.a = a; generalize c.b = b; generalize c.c = c'
          revert j a b c'; decide
        rcases this with rfl | rfl | rfl
        · simp
        · simp [hab.symm]
        · simp [hac.symm, hbc.symm]
      have hcases : p u = p (fun j => if j = c.a then u c.a else if j = c.b then u c.b else false) ∨
          p u = p (fun j => if j = c.a then u c.a else if j = c.b then u c.b else true) := by
        cases hcc : u c.c
        · left; conv_lhs => rw [hu, hcc]
        · right; conv_lhs => rw [hu, hcc]
      have : p u = c.lo p (u c.a) (u c.b) ∨ p u = c.hi p (u c.a) (u c.b) := by
        unfold JenCert.lo JenCert.hi
        rcases hcases with h | h <;> rw [h]
        · rcases le_total (p (fun j => if j = c.a then u c.a else if j = c.b then u c.b else false))
            (p (fun j => if j = c.a then u c.a else if j = c.b then u c.b else true)) with h' | h'
          · left; rw [min_eq_left h']
          · right; rw [max_eq_left h']
        · rcases le_total (p (fun j => if j = c.a then u c.a else if j = c.b then u c.b else false))
            (p (fun j => if j = c.a then u c.a else if j = c.b then u c.b else true)) with h' | h'
          · right; rw [max_eq_right h']
          · left; rw [min_eq_right h']
      rcases this with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    · intro ua ub t hL hR
      have := (ha ua ub).nonneg hL hR
      simp only [ConvexQuadratic.eval, cellQuad]
      push_cast at this ⊢
      nlinarith
    · intro ua t hL hR
      have := (hb ua).nonneg (t := t) (by push_cast; exact hL) (by push_cast; exact hR)
      simp only [ConvexQuadratic.eval, bernVar]
      push_cast at this ⊢
      nlinarith
    · intro t hL hR
      have := hc.nonneg (t := t) (by push_cast; exact hL) (by push_cast; exact hR)
      simp only [ConvexQuadratic.eval, bernVar]
      push_cast at this ⊢
      nlinarith
  · intro S hS
    unfold nestedFamily at hS; unfold nestedWeights
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    rw [if_neg hS.1, if_neg hS.2.1, if_neg hS.2.2]

/-- Validity of a nested-chain certificate as a local certificate for the gate `φ`. -/
def JenCert.gateOk (c : JenCert) (φ : (Fin 3 → Bool) → Bool) (F : Finset (Fin 3)) (d₁ d₂ : ℚ)
    (p : List ℚ) (γ : ℚ) : Prop :=
  (∀ i : Fin (2 ^ 3), gateP φ F d₁ d₂ (vecOf 3 i) = lk p i) ∧
  c.ok (fun u => lk p ((if u 0 then 1 else 0) + (if u 1 then 2 else 0) + (if u 2 then 4 else 0))) ∧
  (∀ S, 0 ≤ c.wt S) ∧ ∑ S : Finset (Fin 3), c.wt S ≤ 1 ∧
  ∑ S : Finset (Fin 3), c.wt S * (((S ∩ F).card : ℚ) + (1 - 2 * d₂) ^ 2 * ((S \ F).card : ℚ)) ≤ γ

instance (c : JenCert) (φ : (Fin 3 → Bool) → Bool) (F : Finset (Fin 3)) (d₁ d₂ : ℚ)
    (p : List ℚ) (γ : ℚ) : Decidable (c.gateOk φ F d₁ d₂ p γ) := by
  unfold JenCert.gateOk; infer_instance

theorem JenCert.localCert {c : JenCert} {φ : (Fin 3 → Bool) → Bool} {F : Finset (Fin 3)}
    {d₁ d₂ : ℚ} (h : 0 ≤ d₁ ∧ d₁ ≤ 1 / 2 ∧ 0 ≤ d₂ ∧ d₂ ≤ 1 / 2) {p : List ℚ} {γ : ℚ}
    (hc : c.gateOk φ F d₁ d₂ p γ) : LocalCert (ratSplit d₁ d₂ h) φ F (γ : ℝ) := by
  obtain ⟨hp, hok, h0, h1, h2⟩ := hc
  have h0' : ∀ S, (0 : ℝ) ≤ ((c.wt S : ℚ) : ℝ) := fun S => by exact_mod_cast h0 S
  have h1' : ∑ S : Finset (Fin 3), ((c.wt S : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h1
  refine ⟨fun S => ((c.wt S : ℚ) : ℝ), h0', h1', ?_,
    JenCert.sound hok _ (fun u => ?_)⟩
  · have : ((∑ S : Finset (Fin 3), c.wt S * (((S ∩ F).card : ℚ) +
      (1 - 2 * d₂) ^ 2 * ((S \ F).card : ℚ)) : ℚ) : ℝ) ≤ (γ : ℝ) := by exact_mod_cast h2
    refine le_trans (le_of_eq ?_) this
    unfold NoiseSplit.η₂ ratSplit
    push_cast; rfl
  · have hcode : ∀ v : Fin 3 → Bool, ∃ i : Fin (2 ^ 3), vecOf 3 i = v ∧
        (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) = i.1 := by decide
    obtain ⟨i, hi, hcd⟩ := hcode u
    rw [hcd, ← hp i, hi]
    exact gateP_cast φ F d₁ d₂ _ _ _ _ _

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

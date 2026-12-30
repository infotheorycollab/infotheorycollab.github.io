import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Basic

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-- Probability distribution on the finite alphabet `Fin k`. -/
structure Dist (k : ℕ) where
  prob : Fin k → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  sum_eq_one : ∑ i : Fin k, prob i = 1

instance (k : ℕ) : CoeFun (Dist k) (fun _ => Fin k → ℝ) :=
  ⟨Dist.prob⟩

@[simp] lemma Dist.prob_nonneg {k : ℕ} (P : Dist k) (i : Fin k) : 0 ≤ P i := P.nonneg i
@[simp] lemma Dist.sum_prob {k : ℕ} (P : Dist k) : ∑ i : Fin k, P i = 1 := P.sum_eq_one

lemma Dist.prob_le_one {k : ℕ} (P : Dist k) (i : Fin k) : P i ≤ 1 := by
  have h := Finset.single_le_sum (f := P.prob) (fun j _ => P.nonneg j) (Finset.mem_univ i)
  linarith [P.sum_eq_one]

/-- Total variation distance on `Fin k`: `‖P - Q‖_TV = (1/2) ∑_i |P_i - Q_i|`. -/
noncomputable def tvDist {k : ℕ} (P Q : Dist k) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k, |P i - Q i|

lemma tvDist_nonneg {k : ℕ} (P Q : Dist k) : 0 ≤ tvDist P Q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma tvDist_comm {k : ℕ} (P Q : Dist k) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm (P i) (Q i)

/-- Identity `‖P - Q‖_TV = 1 - ∑_i min(P_i, Q_i)`. -/
theorem tvDist_eq_one_sub_sum_min {k : ℕ} (P Q : Dist k) :
    tvDist P Q = 1 - ∑ i : Fin k, min (P i) (Q i) := by
  unfold tvDist
  have hterm : ∀ i : Fin k, |P i - Q i| = P i + Q i - 2 * min (P i) (Q i) := by
    intro i
    by_cases h : P i ≤ Q i
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · have h' : Q i < P i := lt_of_not_ge h
      rw [abs_of_pos (sub_pos.mpr h'), min_eq_right h'.le]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    P.sum_eq_one, Q.sum_eq_one]
  ring

/-- Competing sample-complexity scale `A(k, ε, ℓ) = k / (ε² 2^{ℓ/2})`. -/
noncomputable def scaleA (k : ℕ) (ε ℓ : ℝ) : ℝ :=
  (k : ℝ) / (ε ^ 2 * (2 : ℝ) ^ (ℓ / 2))

/-- Competing sample-complexity scale `B(k, ε) = k^{2/3} (1 - ε)^{1/3} / ε^{4/3}`. -/
noncomputable def scaleB (k : ℕ) (ε : ℝ) : ℝ :=
  ((k : ℝ) ^ ((2 : ℝ) / 3) * (1 - ε) ^ ((1 : ℝ) / 3)) / ε ^ ((4 : ℝ) / 3)

/-- Explicit universal lower-bound constant `c_0 = 2.4 × 10^{-6}`. -/
noncomputable def c0 : ℝ := 2.4e-6

/-- Explicit universal upper-bound constant `C_0 = 8.04 × 10^7`. -/
noncomputable def C0 : ℝ := 8.04e7

/-- Fixed-length `⌊ℓ⌋`-bit alphabet size `2^{⌊ℓ⌋}`. -/
noncomputable def fixedBudget (ℓ : ℝ) : ℕ := 2 ^ ⌊ℓ⌋₊

/-- Variable-length `≤ ⌊ℓ⌋`-bit alphabet size `2^{⌊ℓ⌋ + 1} - 1`. -/
noncomputable def varBudget (ℓ : ℝ) : ℕ := 2 ^ (⌊ℓ⌋₊ + 1) - 1

/-- Product probability of `n` i.i.d. draws from `P`. -/
noncomputable def prodProb {k n : ℕ} (P : Dist k) (x : Fin n → Fin k) : ℝ :=
  ∏ i : Fin n, P (x i)

lemma prodProb_nonneg {k n : ℕ} (P : Dist k) (x : Fin n → Fin k) : 0 ≤ prodProb P x :=
  Finset.prod_nonneg (fun i _ => P.nonneg (x i))

lemma sum_prodProb {k n : ℕ} (P : Dist k) : ∑ x : Fin n → Fin k, prodProb P x = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum]
  simp [P.sum_eq_one]

/-- Deterministic non-interactive (NI) protocol with `2n` users and message alphabet `Y`. -/
structure DetNIProtocol (k n : ℕ) (Y : Type) where
  encP : Fin n → Fin k → Y
  encQ : Fin n → Fin k → Y
  decide : (Fin n → Y) → (Fin n → Y) → Bool

/-- Acceptance probability of a deterministic NI protocol on `(P, Q)`. -/
noncomputable def DetNIProtocol.acceptProb {k n : ℕ} {Y : Type}
    (prot : DetNIProtocol k n Y) (P Q : Dist k) : ℝ :=
  ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
    prodProb P x * prodProb Q y *
      (if prot.decide (fun i => prot.encP i (x i)) (fun i => prot.encQ i (y i)) then (1 : ℝ) else 0)

lemma DetNIProtocol.acceptProb_nonneg {k n : ℕ} {Y : Type}
    (prot : DetNIProtocol k n Y) (P Q : Dist k) : 0 ≤ prot.acceptProb P Q := by
  unfold DetNIProtocol.acceptProb
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  have h1 := prodProb_nonneg P x
  have h2 := prodProb_nonneg Q y
  split_ifs <;> positivity

lemma DetNIProtocol.acceptProb_le_one {k n : ℕ} {Y : Type}
    (prot : DetNIProtocol k n Y) (P Q : Dist k) : prot.acceptProb P Q ≤ 1 := by
  unfold DetNIProtocol.acceptProb
  calc
    ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
        prodProb P x * prodProb Q y *
          (if prot.decide (fun i => prot.encP i (x i)) (fun i => prot.encQ i (y i)) then (1 : ℝ) else 0)
      ≤ ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k, prodProb P x * prodProb Q y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have h := mul_nonneg (prodProb_nonneg P x) (prodProb_nonneg Q y)
        split_ifs <;> linarith
    _ = (∑ x : Fin n → Fin k, prodProb P x) * (∑ y : Fin n → Fin k, prodProb Q y) := by
        rw [Finset.sum_mul_sum]
    _ = 1 := by rw [sum_prodProb, sum_prodProb, mul_one]

/-- Public-coin non-interactive (NI) protocol with shared randomness `μ : PMF U`. -/
structure NIProtocol (k n : ℕ) (Y : Type) where
  U : Type
  μ : PMF U
  prot : U → DetNIProtocol k n Y

/-- Acceptance probability of a public-coin NI protocol. -/
noncomputable def NIProtocol.acceptProb {k n : ℕ} {Y : Type}
    (π : NIProtocol k n Y) (P Q : Dist k) : ℝ :=
  ∑' u : π.U, (π.μ u).toReal * (π.prot u).acceptProb P Q

/-- Deterministic sequentially interactive (SI) protocol with `2n` users,
    possibly transcript-adaptive speaking order, and message alphabet `Y`. -/
structure DetSIProtocol (k n : ℕ) (Y : Type) where
  speaker : (r : ℕ) → r < 2 * n → (Fin r → Y) → Fin n ⊕ Fin n
  speaker_inj : ∀ H : Fin (2 * n) → Y,
    Function.Injective (fun r : Fin (2 * n) =>
      speaker r.1 r.2 (fun j : Fin r.1 => H ⟨j.1, lt_trans j.2 r.2⟩))
  enc : (r : ℕ) → r < 2 * n → (Fin r → Y) → Fin k → Y
  decide : (Fin (2 * n) → Y) → Bool

/-- Run the first `r` steps (`r ≤ 2n`) of a deterministic SI protocol on samples `(x, y)`. -/
def DetSIProtocol.runPrefix {k n : ℕ} {Y : Type} (prot : DetSIProtocol k n Y)
    (x y : Fin n → Fin k) : (r : ℕ) → r ≤ 2 * n → Fin r → Y
  | 0, _, j => Fin.elim0 j
  | r + 1, hr, j =>
    let prev := prot.runPrefix x y r (Nat.le_of_lt hr)
    if hj : j.1 < r then
      prev ⟨j.1, hj⟩
    else
      prot.enc r hr prev (Sum.elim x y (prot.speaker r hr prev))

/-- Full transcript of a deterministic SI protocol on samples `(x, y)`. -/
def DetSIProtocol.runTranscript {k n : ℕ} {Y : Type} (prot : DetSIProtocol k n Y)
    (x y : Fin n → Fin k) : Fin (2 * n) → Y :=
  prot.runPrefix x y (2 * n) le_rfl

lemma DetSIProtocol.runPrefix_agree {k n : ℕ} {Y : Type} (prot : DetSIProtocol k n Y)
    (x y : Fin n → Fin k) :
    ∀ (r s : ℕ) (hr : r ≤ 2 * n) (hs : s ≤ 2 * n) (hrs : r ≤ s) (j : Fin r),
      prot.runPrefix x y s hs ⟨j.1, lt_of_lt_of_le j.2 hrs⟩ = prot.runPrefix x y r hr j := by
  intro r s hr hs hrs j
  induction s with
  | zero =>
    have : r = 0 := Nat.eq_zero_of_le_zero hrs
    subst this
    exact Fin.elim0 j
  | succ s ih =>
    by_cases h : r ≤ s
    · simp only [DetSIProtocol.runPrefix]
      have hj : j.1 < s := lt_of_lt_of_le j.2 h
      rw [dite_eq_left hj]
      exact ih (Nat.le_of_lt hs) h
    · have hrs' : r = s + 1 := Nat.le_antisymm hrs (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
      subst hrs'
      rfl

lemma DetSIProtocol.runTranscript_step {k n : ℕ} {Y : Type} (prot : DetSIProtocol k n Y)
    (x y : Fin n → Fin k) (r : ℕ) (hr : r < 2 * n) :
    prot.runTranscript x y ⟨r, hr⟩ =
      prot.enc r hr (fun j : Fin r => prot.runTranscript x y ⟨j.1, lt_trans j.2 hr⟩)
        (Sum.elim x y (prot.speaker r hr
          (fun j : Fin r => prot.runTranscript x y ⟨j.1, lt_trans j.2 hr⟩))) := by
  have h1 : prot.runTranscript x y ⟨r, hr⟩ =
      prot.runPrefix x y (r + 1) (Nat.succ_le_of_lt hr) ⟨r, Nat.lt_succ_self r⟩ :=
    prot.runPrefix_agree x y (r + 1) (2 * n) (Nat.succ_le_of_lt hr) le_rfl (Nat.succ_le_of_lt hr)
      ⟨r, Nat.lt_succ_self r⟩
  rw [h1]
  simp only [DetSIProtocol.runPrefix, lt_irrefl, ↓reduceDIte]
  have hprev : (fun j : Fin r => prot.runTranscript x y ⟨j.1, lt_trans j.2 hr⟩) =
      prot.runPrefix x y r (Nat.le_of_lt hr) := by
    funext j
    exact prot.runPrefix_agree x y r (2 * n) (Nat.le_of_lt hr) le_rfl (Nat.le_of_lt hr) j
  rw [hprev]

/-- Acceptance probability of a deterministic SI protocol on `(P, Q)`. -/
noncomputable def DetSIProtocol.acceptProb {k n : ℕ} {Y : Type}
    (prot : DetSIProtocol k n Y) (P Q : Dist k) : ℝ :=
  ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
    prodProb P x * prodProb Q y *
      (if prot.decide (prot.runTranscript x y) then (1 : ℝ) else 0)

lemma DetSIProtocol.acceptProb_nonneg {k n : ℕ} {Y : Type}
    (prot : DetSIProtocol k n Y) (P Q : Dist k) : 0 ≤ prot.acceptProb P Q := by
  unfold DetSIProtocol.acceptProb
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  have h1 := prodProb_nonneg P x
  have h2 := prodProb_nonneg Q y
  split_ifs <;> positivity

lemma DetSIProtocol.acceptProb_le_one {k n : ℕ} {Y : Type}
    (prot : DetSIProtocol k n Y) (P Q : Dist k) : prot.acceptProb P Q ≤ 1 := by
  unfold DetSIProtocol.acceptProb
  calc
    ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
        prodProb P x * prodProb Q y *
          (if prot.decide (prot.runTranscript x y) then (1 : ℝ) else 0)
      ≤ ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k, prodProb P x * prodProb Q y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have h := mul_nonneg (prodProb_nonneg P x) (prodProb_nonneg Q y)
        split_ifs <;> linarith
    _ = (∑ x : Fin n → Fin k, prodProb P x) * (∑ y : Fin n → Fin k, prodProb Q y) := by
        rw [Finset.sum_mul_sum]
    _ = 1 := by rw [sum_prodProb, sum_prodProb, mul_one]

/-- Public-coin sequentially interactive (SI) protocol with shared randomness `μ : PMF U`. -/
structure SIProtocol (k n : ℕ) (Y : Type) where
  U : Type
  μ : PMF U
  prot : U → DetSIProtocol k n Y

/-- Acceptance probability of a public-coin SI protocol. -/
noncomputable def SIProtocol.acceptProb {k n : ℕ} {Y : Type}
    (π : SIProtocol k n Y) (P Q : Dist k) : ℝ :=
  ∑' u : π.U, (π.μ u).toReal * (π.prot u).acceptProb P Q

/-- Deterministic centralized protocol with `n` samples from `P` and `n` samples from `Q`. -/
structure DetCentralProtocol (k n : ℕ) where
  decide : (Fin n → Fin k) → (Fin n → Fin k) → Bool

/-- Acceptance probability of a deterministic centralized protocol. -/
noncomputable def DetCentralProtocol.acceptProb {k n : ℕ}
    (prot : DetCentralProtocol k n) (P Q : Dist k) : ℝ :=
  ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
    prodProb P x * prodProb Q y * (if prot.decide x y then (1 : ℝ) else 0)

lemma DetCentralProtocol.acceptProb_nonneg {k n : ℕ}
    (prot : DetCentralProtocol k n) (P Q : Dist k) : 0 ≤ prot.acceptProb P Q := by
  unfold DetCentralProtocol.acceptProb
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  have h1 := prodProb_nonneg P x
  have h2 := prodProb_nonneg Q y
  split_ifs <;> positivity

lemma DetCentralProtocol.acceptProb_le_one {k n : ℕ}
    (prot : DetCentralProtocol k n) (P Q : Dist k) : prot.acceptProb P Q ≤ 1 := by
  unfold DetCentralProtocol.acceptProb
  calc
    ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
        prodProb P x * prodProb Q y * (if prot.decide x y then (1 : ℝ) else 0)
      ≤ ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k, prodProb P x * prodProb Q y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have h := mul_nonneg (prodProb_nonneg P x) (prodProb_nonneg Q y)
        split_ifs <;> linarith
    _ = (∑ x : Fin n → Fin k, prodProb P x) * (∑ y : Fin n → Fin k, prodProb Q y) := by
        rw [Finset.sum_mul_sum]
    _ = 1 := by rw [sum_prodProb, sum_prodProb, mul_one]

/-- Public-coin centralized protocol. -/
structure CentralProtocol (k n : ℕ) where
  U : Type
  μ : PMF U
  prot : U → DetCentralProtocol k n

/-- Acceptance probability of a public-coin centralized protocol. -/
noncomputable def CentralProtocol.acceptProb {k n : ℕ}
    (π : CentralProtocol k n) (P Q : Dist k) : ℝ :=
  ∑' u : π.U, (π.μ u).toReal * (π.prot u).acceptProb P Q

/-- Validity of a closeness tester at separation `ε`:
    accepts with probability `≥ 2/3` when `P = Q` and rejects with probability `≥ 2/3`
    (i.e. accepts with probability `≤ 1/3`) when `‖P - Q‖_TV ≥ ε`. -/
def IsValidTester {k : ℕ} (acc : Dist k → Dist k → ℝ) (ε : ℝ) : Prop :=
  (∀ P : Dist k, (2 / 3 : ℝ) ≤ acc P P) ∧
  (∀ P Q : Dist k, ε ≤ tvDist P Q → acc P Q ≤ (1 / 3 : ℝ))

def ValidNI (k : ℕ) (ε : ℝ) (L_max n : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y), Fintype.card Y ≤ L_max ∧
    ∃ π : NIProtocol k n Y, IsValidTester π.acceptProb ε

def ValidSI (k : ℕ) (ε : ℝ) (L_max n : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y), Fintype.card Y ≤ L_max ∧
    ∃ π : SIProtocol k n Y, IsValidTester π.acceptProb ε

def ValidCentral (k : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ π : CentralProtocol k n, IsValidTester π.acceptProb ε

/-- Minimax sample complexities `n^*_NI`, `n^*_SI`, `n^*_central`. -/
noncomputable def nStarNI (k : ℕ) (ε : ℝ) (L_max : ℕ) : ℕ :=
  sInf { n : ℕ | ValidNI k ε L_max n }

noncomputable def nStarSI (k : ℕ) (ε : ℝ) (L_max : ℕ) : ℕ :=
  sInf { n : ℕ | ValidSI k ε L_max n }

noncomputable def nStarCentral (k : ℕ) (ε : ℝ) : ℕ :=
  sInf { n : ℕ | ValidCentral k ε n }

/-- Every deterministic NI protocol embeds into a deterministic SI protocol
    with identical acceptance probabilities. -/
def DetNIProtocol.toSI {k n : ℕ} {Y : Type} (prot : DetNIProtocol k n Y) :
    DetSIProtocol k n Y where
  speaker r hr _ :=
    if h : r < n then Sum.inl ⟨r, h⟩ else Sum.inr ⟨r - n, by omega⟩
  speaker_inj _ r₁ r₂ h := by
    simp only at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by simpa using h)
    · exact Fin.ext (by
        have : r₁.1 - n = r₂.1 - n := by simpa using h
        omega)
  enc r hr _ :=
    if h : r < n then prot.encP ⟨r, h⟩ else prot.encQ ⟨r - n, by omega⟩
  decide H :=
    prot.decide
      (fun i : Fin n => H ⟨i.1, by omega⟩)
      (fun i : Fin n => H ⟨n + i.1, by omega⟩)

lemma DetNIProtocol.toSI_acceptProb {k n : ℕ} {Y : Type}
    (prot : DetNIProtocol k n Y) (P Q : Dist k) :
    prot.toSI.acceptProb P Q = prot.acceptProb P Q := by
  unfold DetSIProtocol.acceptProb DetNIProtocol.acceptProb
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  have hP : (fun i : Fin n => prot.toSI.runTranscript x y ⟨i.1, by omega⟩) =
      (fun i : Fin n => prot.encP i (x i)) := by
    funext i
    rw [DetSIProtocol.runTranscript_step]
    simp [DetNIProtocol.toSI, i.2]
  have hQ : (fun i : Fin n => prot.toSI.runTranscript x y ⟨n + i.1, by omega⟩) =
      (fun i : Fin n => prot.encQ i (y i)) := by
    funext i
    rw [DetSIProtocol.runTranscript_step]
    have hn : ¬ (n + i.1 < n) := by omega
    simp [DetNIProtocol.toSI, hn]
  have hdec : prot.toSI.decide (prot.toSI.runTranscript x y) =
      prot.decide (fun i => prot.encP i (x i)) (fun i => prot.encQ i (y i)) := by
    change prot.decide
      (fun i : Fin n => prot.toSI.runTranscript x y ⟨i.1, by omega⟩)
      (fun i : Fin n => prot.toSI.runTranscript x y ⟨n + i.1, by omega⟩) = _
    rw [hP, hQ]
  rw [hdec]

/-- Every public-coin NI protocol embeds into a public-coin SI protocol. -/
def NIProtocol.toSI {k n : ℕ} {Y : Type} (π : NIProtocol k n Y) : SIProtocol k n Y where
  U := π.U
  μ := π.μ
  prot u := (π.prot u).toSI

lemma NIProtocol.toSI_acceptProb {k n : ℕ} {Y : Type}
    (π : NIProtocol k n Y) (P Q : Dist k) :
    π.toSI.acceptProb P Q = π.acceptProb P Q := by
  unfold SIProtocol.acceptProb NIProtocol.acceptProb NIProtocol.toSI
  simp_rw [DetNIProtocol.toSI_acceptProb]

/-- Every deterministic SI protocol can be simulated centrally. -/
def DetSIProtocol.toCentral {k n : ℕ} {Y : Type} (prot : DetSIProtocol k n Y) :
    DetCentralProtocol k n where
  decide x y := prot.decide (prot.runTranscript x y)

lemma DetSIProtocol.toCentral_acceptProb {k n : ℕ} {Y : Type}
    (prot : DetSIProtocol k n Y) (P Q : Dist k) :
    prot.toCentral.acceptProb P Q = prot.acceptProb P Q := rfl

/-- Every public-coin SI protocol can be simulated centrally. -/
def SIProtocol.toCentral {k n : ℕ} {Y : Type} (π : SIProtocol k n Y) : CentralProtocol k n where
  U := π.U
  μ := π.μ
  prot u := (π.prot u).toCentral

lemma SIProtocol.toCentral_acceptProb {k n : ℕ} {Y : Type}
    (π : SIProtocol k n Y) (P Q : Dist k) :
    π.toCentral.acceptProb P Q = π.acceptProb P Q := rfl

/-- Every centralized protocol is a valid NI protocol with `Y = Fin k`. -/
def DetCentralProtocol.toNI {k n : ℕ} (prot : DetCentralProtocol k n) :
    DetNIProtocol k n (Fin k) where
  encP _ x := x
  encQ _ y := y
  decide := prot.decide

lemma DetCentralProtocol.toNI_acceptProb {k n : ℕ}
    (prot : DetCentralProtocol k n) (P Q : Dist k) :
    prot.toNI.acceptProb P Q = prot.acceptProb P Q := rfl

def CentralProtocol.toNI {k n : ℕ} (π : CentralProtocol k n) : NIProtocol k n (Fin k) where
  U := π.U
  μ := π.μ
  prot u := (π.prot u).toNI

lemma CentralProtocol.toNI_acceptProb {k n : ℕ}
    (π : CentralProtocol k n) (P Q : Dist k) :
    π.toNI.acceptProb P Q = π.acceptProb P Q := rfl

lemma ValidNI.toValidSI {k : ℕ} {ε : ℝ} {L_max n : ℕ}
    (h : ValidNI k ε L_max n) : ValidSI k ε L_max n := by
  rcases h with ⟨Y, hFin, hcard, π, hval⟩
  refine ⟨Y, hFin, hcard, π.toSI, ?_⟩
  simpa [IsValidTester, NIProtocol.toSI_acceptProb] using hval

lemma ValidSI.toValidCentral {k : ℕ} {ε : ℝ} {L_max n : ℕ}
    (h : ValidSI k ε L_max n) : ValidCentral k ε n := by
  rcases h with ⟨Y, _, _, π, hval⟩
  exact ⟨π.toCentral, hval⟩

lemma ValidCentral.toValidSI {k : ℕ} {ε : ℝ} {n : ℕ}
    (h : ValidCentral k ε n) : ValidSI k ε k n := by
  rcases h with ⟨π, hval⟩
  refine ⟨Fin k, inferInstance, by simp, π.toNI.toSI, ?_⟩
  simpa [IsValidTester, NIProtocol.toSI_acceptProb, CentralProtocol.toNI_acceptProb] using hval

lemma nStarSI_le_nStarNI {k : ℕ} {ε : ℝ} {L_max : ℕ}
    (hne : ∃ n, ValidNI k ε L_max n) :
    nStarSI k ε L_max ≤ nStarNI k ε L_max := by
  rcases hne with ⟨n0, hn0⟩
  have hmem : ValidNI k ε L_max (nStarNI k ε L_max) :=
    Nat.sInf_mem (s := { n : ℕ | ValidNI k ε L_max n }) ⟨n0, hn0⟩
  exact Nat.sInf_le hmem.toValidSI

lemma nStarCentral_le_nStarSI {k : ℕ} {ε : ℝ} {L_max : ℕ}
    (hne : ∃ n, ValidSI k ε L_max n) :
    nStarCentral k ε ≤ nStarSI k ε L_max := by
  rcases hne with ⟨n0, hn0⟩
  have hmem : ValidSI k ε L_max (nStarSI k ε L_max) :=
    Nat.sInf_mem (s := { n : ℕ | ValidSI k ε L_max n }) ⟨n0, hn0⟩
  exact Nat.sInf_le hmem.toValidCentral

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting

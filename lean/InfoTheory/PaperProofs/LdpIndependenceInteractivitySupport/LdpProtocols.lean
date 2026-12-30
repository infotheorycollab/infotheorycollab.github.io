import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.GeneralDefs
import InfoTheory.Core.SecurityStats
import InfoTheory.Bridge.Coding

/-!
# Locally Private Testing Protocols, Reverse-KL Chain Rule (Lemma 1), and Subsquare Converse (Lemma 2)

Formalizes:
- Definition 1: Public-coin sequentially interactive (SI) and non-interactive (NI) `ε`-LDP
  independence-testing protocols, induced transcript distribution `Π(P)`, and sample complexities
  `n_SI(k, α, ε)` and `n_NI(k, α, ε)`.
- Lemma 1: Reverse-KL chain rule for SI `ε`-LDP protocols.
- Lemma 2: Uniform-marginal subsquare permutation converse.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

/-! ### Definition 1: Public-Coin SI and NI `ε`-LDP Protocols -/

/-- A public-coin sequentially interactive `ε`-LDP protocol on `Fin k × Fin k` with `n` users,
    public randomness alphabet `U`, and message alphabet `Z`. -/
structure PublicCoinSIProtocol (k n : ℕ) (ε : ℝ) (U Z : Type) [Fintype U] [Fintype Z] where
  pubLaw : ProbDist U
  channel : (t : Fin n) → U → (Fin t.1 → Z) → DMC (Fin k × Fin k) Z
  isLDP : ∀ (t : Fin n) (u : U) (h : Fin t.1 → Z), IsEpsLDP ε (channel t u h)
  decide : U → (Fin n → Z) → Bool

/-- A protocol is non-interactive (NI) if every user's channel depends only on `U`, not on prior
    messages `Z_{<t}`. -/
def PublicCoinSIProtocol.IsNonInteractive {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) : Prop :=
  ∀ (t : Fin n) (u : U) (h₁ h₂ : Fin t.1 → Z), proto.channel t u h₁ = proto.channel t u h₂

/-- Prefix of a transcript `z : Fin n → Z` up to length `r ≤ n`. -/
def transcriptPrefix {n : ℕ} {Z : Type} (r : ℕ) (hr : r ≤ n) (z : Fin n → Z) : Fin r → Z :=
  fun i => z ⟨i.1, lt_of_lt_of_le i.2 hr⟩

/-- One-step conditional output probability `P_{Z_t | u, h}(z) = ∑_x P(x) Q_t(z | x; u, h)`. -/
def stepOutputDist {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k))
    (t : Fin n) (u : U) (h : Fin t.1 → Z) : ProbDist Z where
  pmf := fun z => ∑ x : Fin k × Fin k, P.pmf x * (proto.channel t u h).trans x z
  nonneg := fun z => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((proto.channel t u h).nonneg x z)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (proto.channel t u h).sum_one, mul_one]
    exact P.sum_one

/-- Prefix transcript probability `Π_u(P)(z_{<r}) = ∏_{s < r} P_{Z_s | u, z_{<s}}(z_s)`. -/
def prefixProb {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k))
    (u : U) : (r : ℕ) → (hr : r ≤ n) → (Fin r → Z) → ℝ
  | 0, _, _ => 1
  | r + 1, hr, z =>
      prefixProb proto P u r (Nat.le_of_succ_le hr) (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) *
        (stepOutputDist proto P ⟨r, hr⟩ u (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).pmf
          (z ⟨r, Nat.lt_succ_self r⟩)

lemma prefixProb_nonneg {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k)) (u : U) :
    ∀ (r : ℕ) (hr : r ≤ n) (z : Fin r → Z), 0 ≤ prefixProb proto P u r hr z
  | 0, _, _ => by simp [prefixProb]
  | r + 1, hr, z =>
      mul_nonneg (prefixProb_nonneg proto P u r (Nat.le_of_succ_le hr) _)
        ((stepOutputDist proto P ⟨r, hr⟩ u _).nonneg _)

/-- Equivalence `(Fin (r + 1) → Z) ≃ (Fin r → Z) × Z` via `Fin.snoc`. -/
def finSuccFunEquiv (r : ℕ) (Z : Type) : (Fin (r + 1) → Z) ≃ (Fin r → Z) × Z where
  toFun z := (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩, z ⟨r, Nat.lt_succ_self r⟩)
  invFun p := fun i => if h : i.1 < r then p.1 ⟨i.1, h⟩ else p.2
  left_inv z := by
    funext i
    by_cases h : i.1 < r
    · simp [h]
    · have hi : i = ⟨r, Nat.lt_succ_self r⟩ := by
        apply Fin.ext; simp only [Fin.val_mk]; have := i.2; omega
      simp [hi]
  right_inv p := by
    rcases p with ⟨f, z⟩
    ext i
    · simp [i.2]
    · simp

lemma prefixProb_sum_one {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k)) (u : U) :
    ∀ (r : ℕ) (hr : r ≤ n), ∑ z : Fin r → Z, prefixProb proto P u r hr z = 1
  | 0, _ => by simp [prefixProb]
  | r + 1, hr => by
      rw [← Equiv.sum_comp (finSuccFunEquiv r Z).symm, Fintype.sum_prod_type]
      have hterm (f : Fin r → Z) (z : Z) :
          prefixProb proto P u (r + 1) hr ((finSuccFunEquiv r Z).symm (f, z)) =
            prefixProb proto P u r (Nat.le_of_succ_le hr) f *
              (stepOutputDist proto P ⟨r, hr⟩ u f).pmf z := by
        simp only [prefixProb, finSuccFunEquiv, Equiv.coe_fn_symm_mk]
        congr 1
        · congr 1; funext i; simp [i.2]
        · have hf : (fun i : Fin r => if h : i.1 < r then f ⟨i.1, h⟩ else z) = f := by
            funext i; simp [i.2]
          simp [hf]
      simp_rw [hterm, ← Finset.mul_sum, (stepOutputDist proto P ⟨r, hr⟩ u _).sum_one, mul_one]
      exact prefixProb_sum_one proto P u r (Nat.le_of_succ_le hr)

/-- Prefix transcript distribution `Π(P)` on `U × (Fin r → Z)`. -/
def prefixDist {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k))
    (r : ℕ) (hr : r ≤ n) : ProbDist (U × (Fin r → Z)) where
  pmf := fun uz => proto.pubLaw.pmf uz.1 * prefixProb proto P uz.1 r hr uz.2
  nonneg := fun uz => mul_nonneg (proto.pubLaw.nonneg uz.1) (prefixProb_nonneg proto P uz.1 r hr uz.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, prefixProb_sum_one proto P _ r hr, mul_one]
    exact proto.pubLaw.sum_one

/-- Full transcript distribution `Π(P)` on `U × (Fin n → Z)`. -/
def transcriptDist {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k)) :
    ProbDist (U × (Fin n → Z)) :=
  prefixDist proto P n le_rfl

/-- Probability of outputting `b : Bool` under `P`. -/
def outputProb {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k)) (b : Bool) : ℝ :=
  ∑ uz : U × (Fin n → Z), if proto.decide uz.1 uz.2 = b then (transcriptDist proto P).pmf uz else 0

/-- A protocol solves independence testing at distance `α` if Type I and Type II errors are `≤ 1/3`. -/
def SolvesIndependenceTesting {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (α : ℝ) : Prop :=
  (∀ a b : ProbDist (Fin k), (2 / 3 : ℝ) ≤ outputProb proto (a.prod b) false) ∧
  (∀ P : ProbDist (Fin k × Fin k), AlternativeK k α P → (2 / 3 : ℝ) ≤ outputProb proto P true)

/-- Achievability by a public-coin SI `ε`-LDP protocol with `n` users. -/
def AchievableSI (k n : ℕ) (α ε : ℝ) : Prop :=
  ∃ (mU mZ : ℕ) (proto : PublicCoinSIProtocol k n ε (Fin mU) (Fin mZ)),
    SolvesIndependenceTesting proto α

/-- Achievability by a public-coin NI `ε`-LDP protocol with `n` users. -/
def AchievableNI (k n : ℕ) (α ε : ℝ) : Prop :=
  ∃ (mU mZ : ℕ) (proto : PublicCoinSIProtocol k n ε (Fin mU) (Fin mZ)),
    proto.IsNonInteractive ∧ SolvesIndependenceTesting proto α

/-- Sequentially interactive sample complexity `n_SI(k, α, ε)`. -/
noncomputable def nSI (k : ℕ) (α ε : ℝ) : ℕ :=
  sInf { n : ℕ | 1 ≤ n ∧ AchievableSI k n α ε }

/-- Non-interactive sample complexity `n_NI(k, α, ε)`. -/
noncomputable def nNI (k : ℕ) (α ε : ℝ) : ℕ :=
  sInf { n : ℕ | 1 ≤ n ∧ AchievableNI k n α ε }

lemma nSI_le_nNI (k : ℕ) (α ε : ℝ) (h : ∃ n, 1 ≤ n ∧ AchievableNI k n α ε) :
    nSI k α ε ≤ nNI k α ε := by
  obtain ⟨n₀, hn₀⟩ := h
  apply csInf_le_csInf (OrderBot.bddBelow _) ⟨n₀, hn₀⟩
  rintro n ⟨hn, mU, mZ, proto, _, hsol⟩
  exact ⟨hn, mU, mZ, proto, hsol⟩

/-! ### Lemma 1: Reverse-KL Chain Rule for SI `ε`-LDP Protocols -/

/-- Natural-logarithm KL divergence `KL(P ‖ Q) = ∑ P(a) ln(P(a) / Q(a))` in nats. -/
noncomputable def klNat {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / Q.pmf a)

lemma klNat_eq_log2_mul_klDivergence {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klNat P Q = Real.log 2 * klDivergence P Q := by
  unfold klNat klDivergence log2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · ring
  · have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]

/-- Pinsker's inequality in nats: `2 TV(P, Q)² ≤ KL_nat(P ‖ Q)` whenever `P ≪ Q`. -/
lemma pinsker_nat {α : Type*} [Fintype α] (P Q : ProbDist α) (hac : AbsCont P Q) :
    2 * (tvDistance P Q) ^ 2 ≤ klNat P Q := by
  rw [klNat_eq_log2_mul_klDivergence]
  exact pinsker_inequality P Q hac

/-- `KL_nat(P ‖ Q) ≤ χ²(P ‖ Q)` whenever `P ≪ Q`. -/
lemma klNat_le_chiSq {α : Type*} [Fintype α] (P Q : ProbDist α) (hac : AbsCont P Q) :
    klNat P Q ≤ ∑ a : α, if Q.pmf a ≤ 0 then 0 else (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a := by
  have hterm (a : α) :
      (if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / Q.pmf a)) ≤
        (if Q.pmf a ≤ 0 then 0 else (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a) + (P.pmf a - Q.pmf a) := by
    by_cases hq : Q.pmf a ≤ 0
    · have hq0 : Q.pmf a = 0 := le_antisymm hq (Q.nonneg a)
      have hp0 : P.pmf a = 0 := hac a hq0
      simp [hq0, hp0]
    · have hq_pos : 0 < Q.pmf a := lt_of_not_ge hq
      by_cases hp : P.pmf a ≤ 0
      · have hp0 : P.pmf a = 0 := le_antisymm hp (P.nonneg a)
        simp only [hp0, le_refl, ↓reduceIte, hq, zero_sub, neg_sq]
        have : (Q.pmf a) ^ 2 / Q.pmf a - Q.pmf a = 0 := by field_simp [hq_pos.ne']; ring
        linarith
      · have hp_pos : 0 < P.pmf a := lt_of_not_ge hp
        simp only [hp, hq, ↓reduceIte]
        have hlog : Real.log (P.pmf a / Q.pmf a) ≤ P.pmf a / Q.pmf a - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have halg : P.pmf a * (P.pmf a / Q.pmf a - 1) =
            (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a + (P.pmf a - Q.pmf a) := by
          field_simp [hq_pos.ne']; ring
        linarith
  calc klNat P Q
      ≤ ∑ a : α, ((if Q.pmf a ≤ 0 then 0 else (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a) +
          (P.pmf a - Q.pmf a)) := Finset.sum_le_sum fun a _ => hterm a
    _ = (∑ a : α, if Q.pmf a ≤ 0 then 0 else (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a) +
          (∑ a : α, P.pmf a - ∑ a : α, Q.pmf a) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ a : α, if Q.pmf a ≤ 0 then 0 else (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a := by
        rw [P.sum_one, Q.sum_one, sub_self, add_zero]

/-- An `ε`-LDP channel induces the same support on every input distribution. -/
lemma stepOutputDist_absCont {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (N P : ProbDist (Fin k × Fin k))
    (t : Fin n) (u : U) (h : Fin t.1 → Z) :
    AbsCont (stepOutputDist proto N t u h) (stepOutputDist proto P t u h) := by
  intro z hz
  have hQ0 : ∀ x : Fin k × Fin k, (proto.channel t u h).trans x z = 0 := by
    -- Pick x₀ with P.pmf x₀ > 0
    have hex : ∃ x₀ : Fin k × Fin k, 0 < P.pmf x₀ := by
      by_contra hall
      push Not at hall
      have hsum : ∑ x : Fin k × Fin k, P.pmf x ≤ 0 := Finset.sum_nonpos fun x _ => hall x
      linarith [P.sum_one]
    obtain ⟨x₀, hx₀⟩ := hex
    have hterm0 : P.pmf x₀ * (proto.channel t u h).trans x₀ z = 0 := by
      have hle : P.pmf x₀ * (proto.channel t u h).trans x₀ z ≤
          (stepOutputDist proto P t u h).pmf z :=
        Finset.single_le_sum (fun x _ => mul_nonneg (P.nonneg x) ((proto.channel t u h).nonneg x z))
          (Finset.mem_univ x₀)
      exact le_antisymm (hle.trans (le_of_eq hz))
        (mul_nonneg hx₀.le ((proto.channel t u h).nonneg x₀ z))
    have hQx₀ : (proto.channel t u h).trans x₀ z = 0 := (mul_eq_zero.mp hterm0).resolve_left hx₀.ne'
    intro x
    have hldp := proto.isLDP t u h x x₀ z
    rw [hQx₀, mul_zero] at hldp
    exact le_antisymm hldp ((proto.channel t u h).nonneg x z)
  simp [stepOutputDist, hQ0]

/-- Transcript distributions under an `ε`-LDP SI protocol are mutually absolutely continuous. -/
lemma prefixDist_absCont {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (N P : ProbDist (Fin k × Fin k)) :
    ∀ (r : ℕ) (hr : r ≤ n), AbsCont (prefixDist proto N r hr) (prefixDist proto P r hr)
  | 0, hr => by
      intro ⟨u, z⟩ hz
      simp only [prefixDist, prefixProb, mul_one] at hz ⊢
      exact hz
  | r + 1, hr => by
      intro ⟨u, z⟩ hz
      simp only [prefixDist, prefixProb] at hz ⊢
      rcases mul_eq_zero.mp hz with hu0 | hprod0
      · simp [hu0]
      · rcases mul_eq_zero.mp hprod0 with hprev0 | hstep0
        · have hprev_ac := prefixDist_absCont proto N P r (Nat.le_of_succ_le hr)
            (u, fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          have hmul0 : proto.pubLaw.pmf u *
              prefixProb proto P u r (Nat.le_of_succ_le hr) (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = 0 := by
            rw [hprev0, mul_zero]
          have hN0 := hprev_ac hmul0
          simp only [prefixDist] at hN0
          rw [← mul_assoc, hN0, zero_mul]
        · have hNstep := stepOutputDist_absCont proto N P ⟨r, hr⟩ u
            (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (z ⟨r, Nat.lt_succ_self r⟩) hstep0
          rw [hNstep, mul_zero, mul_zero]

/-- KL chain rule for `prefixDist`:
    `KL_nat(Π_{≤r}(N) ‖ Π_{≤r}(P)) = ∑_{t < r} E_{u, h ~ Π_{<t}(N)} [KL_nat(N_{Z_t|u,h} ‖ P_{Z_t|u,h})]`. -/
lemma klNat_prefixDist_chain_rule {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (N P : ProbDist (Fin k × Fin k)) :
    ∀ (r : ℕ) (hr : r ≤ n),
      klNat (prefixDist proto N r hr) (prefixDist proto P r hr) =
        ∑ t : Fin r, ∑ uh : U × (Fin t.1 → Z),
          (prefixDist proto N t.1 (lt_of_lt_of_le t.2 hr).le).pmf uh *
            klNat (stepOutputDist proto N ⟨t.1, lt_of_lt_of_le t.2 hr⟩ uh.1 uh.2)
              (stepOutputDist proto P ⟨t.1, lt_of_lt_of_le t.2 hr⟩ uh.1 uh.2)
  | 0, _ => by
      simp only [klNat, prefixDist, prefixProb, mul_one, Finset.univ_eq_empty, Finset.sum_empty]
      refine Finset.sum_eq_zero fun uz _ => ?_
      split_ifs with h
      · rfl
      · have hpos : 0 < proto.pubLaw.pmf uz.1 := lt_of_not_ge h
        rw [div_self hpos.ne', Real.log_one, mul_zero]
  | r + 1, hr => by
      have hr' : r ≤ n := Nat.le_of_succ_le hr
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← klNat_prefixDist_chain_rule proto N P r hr']
      -- Rewrite LHS via finSuccFunEquiv
      unfold klNat
      rw [Fintype.sum_prod_type]
      have hstep (u : U) :
          ∑ z : Fin (r + 1) → Z,
              (if (prefixDist proto N (r + 1) hr).pmf (u, z) ≤ 0 then 0
               else (prefixDist proto N (r + 1) hr).pmf (u, z) *
                 Real.log ((prefixDist proto N (r + 1) hr).pmf (u, z) /
                   (prefixDist proto P (r + 1) hr).pmf (u, z))) =
            (∑ f : Fin r → Z,
              if (prefixDist proto N r hr').pmf (u, f) ≤ 0 then 0
              else (prefixDist proto N r hr').pmf (u, f) *
                Real.log ((prefixDist proto N r hr').pmf (u, f) /
                  (prefixDist proto P r hr').pmf (u, f))) +
            ∑ f : Fin r → Z, (prefixDist proto N r hr').pmf (u, f) *
              klNat (stepOutputDist proto N ⟨r, hr⟩ u f) (stepOutputDist proto P ⟨r, hr⟩ u f) := by
        rw [← Equiv.sum_comp (finSuccFunEquiv r Z).symm, Fintype.sum_prod_type,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hpmf (Q : ProbDist (Fin k × Fin k)) (z : Z) :
            (prefixDist proto Q (r + 1) hr).pmf (u, (finSuccFunEquiv r Z).symm (f, z)) =
              (prefixDist proto Q r hr').pmf (u, f) * (stepOutputDist proto Q ⟨r, hr⟩ u f).pmf z := by
          simp only [prefixDist, prefixProb, finSuccFunEquiv, Equiv.coe_fn_symm_mk]
          have hf : (fun i : Fin r => if h : i.1 < r then f ⟨i.1, h⟩ else z) = f := by
            funext i; simp [i.2]
          simp [hf, mul_assoc]
        simp_rw [hpmf]
        by_cases hNf : (prefixDist proto N r hr').pmf (u, f) ≤ 0
        · have hNf0 : (prefixDist proto N r hr').pmf (u, f) = 0 :=
            le_antisymm hNf ((prefixDist proto N r hr').nonneg _)
          simp [hNf0]
        · have hNf_pos : 0 < (prefixDist proto N r hr').pmf (u, f) := lt_of_not_ge hNf
          have hPf_pos : 0 < (prefixDist proto P r hr').pmf (u, f) := by
            by_contra hle
            have hPf0 : (prefixDist proto P r hr').pmf (u, f) = 0 :=
              le_antisymm (not_lt.mp hle) ((prefixDist proto P r hr').nonneg _)
            have := prefixDist_absCont proto N P r hr' (u, f) hPf0
            linarith
          simp only [hNf, ↓reduceIte, klNat, Finset.mul_sum]
          have hsum_z :
              ∑ z : Z, (if (prefixDist proto N r hr').pmf (u, f) *
                    (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z ≤ 0 then 0
                  else (prefixDist proto N r hr').pmf (u, f) *
                    (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z *
                    Real.log (((prefixDist proto N r hr').pmf (u, f) *
                        (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z) /
                      ((prefixDist proto P r hr').pmf (u, f) *
                        (stepOutputDist proto P ⟨r, hr⟩ u f).pmf z))) =
              (∑ z : Z, (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z *
                ((prefixDist proto N r hr').pmf (u, f) *
                  Real.log ((prefixDist proto N r hr').pmf (u, f) /
                    (prefixDist proto P r hr').pmf (u, f)))) +
              ∑ z : Z, (prefixDist proto N r hr').pmf (u, f) *
                (if (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z ≤ 0 then 0
                 else (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z *
                   Real.log ((stepOutputDist proto N ⟨r, hr⟩ u f).pmf z /
                     (stepOutputDist proto P ⟨r, hr⟩ u f).pmf z)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hNz : (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z ≤ 0
            · have hNz0 : (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z = 0 :=
                le_antisymm hNz ((stepOutputDist proto N ⟨r, hr⟩ u f).nonneg z)
              simp [hNz0]
            · have hNz_pos : 0 < (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z := lt_of_not_ge hNz
              have hPz_pos : 0 < (stepOutputDist proto P ⟨r, hr⟩ u f).pmf z := by
                by_contra hle
                have hPz0 : (stepOutputDist proto P ⟨r, hr⟩ u f).pmf z = 0 :=
                  le_antisymm (not_lt.mp hle) ((stepOutputDist proto P ⟨r, hr⟩ u f).nonneg z)
                have := stepOutputDist_absCont proto N P ⟨r, hr⟩ u f z hPz0
                linarith
              have hprod_pos : 0 < (prefixDist proto N r hr').pmf (u, f) *
                  (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z := mul_pos hNf_pos hNz_pos
              simp only [not_le.mpr hprod_pos, hNz, ↓reduceIte]
              have hdiv : ((prefixDist proto N r hr').pmf (u, f) *
                    (stepOutputDist proto N ⟨r, hr⟩ u f).pmf z) /
                  ((prefixDist proto P r hr').pmf (u, f) *
                    (stepOutputDist proto P ⟨r, hr⟩ u f).pmf z) =
                  ((prefixDist proto N r hr').pmf (u, f) / (prefixDist proto P r hr').pmf (u, f)) *
                    ((stepOutputDist proto N ⟨r, hr⟩ u f).pmf z /
                      (stepOutputDist proto P ⟨r, hr⟩ u f).pmf z) := by ring
              rw [hdiv, Real.log_mul (div_pos hNf_pos hPf_pos).ne' (div_pos hNz_pos hPz_pos).ne']
              ring
          rw [hsum_z, ← Finset.sum_mul, (stepOutputDist proto N ⟨r, hr⟩ u f).sum_one, one_mul]
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rfl

/-- Normalized minimum channel weight `b_z = min_x Q(z | x)` for `k > 0`. -/
noncomputable def channelMinWeight {k : ℕ} (hk : 0 < k) {Z : Type} [Fintype Z]
    (Q : DMC (Fin k × Fin k) Z) (z : Z) : ℝ :=
  Finset.univ.inf' ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩ (fun x => Q.trans x z)

lemma channelMinWeight_le {k : ℕ} (hk : 0 < k) {Z : Type} [Fintype Z]
    (Q : DMC (Fin k × Fin k) Z) (z : Z) (x : Fin k × Fin k) :
    channelMinWeight hk Q z ≤ Q.trans x z :=
  Finset.inf'_le _ (Finset.mem_univ x)

lemma channelMinWeight_nonneg {k : ℕ} (hk : 0 < k) {Z : Type} [Fintype Z]
    (Q : DMC (Fin k × Fin k) Z) (z : Z) :
    0 ≤ channelMinWeight hk Q z :=
  Finset.le_inf' _ _ fun x _ => Q.nonneg x z

lemma sum_channelMinWeight_le_one {k : ℕ} (hk : 0 < k) {Z : Type} [Fintype Z]
    (Q : DMC (Fin k × Fin k) Z) :
    ∑ z : Z, channelMinWeight hk Q z ≤ 1 := by
  let x0 : Fin k × Fin k := (⟨0, hk⟩, ⟨0, hk⟩)
  calc ∑ z : Z, channelMinWeight hk Q z
      ≤ ∑ z : Z, Q.trans x0 z := Finset.sum_le_sum fun z _ => channelMinWeight_le hk Q z x0
    _ = 1 := Q.sum_one x0

/-- Normalized query matrix `f_z(x) = (Q(z|x)/b_z - 1) / (e^ε - 1)` for `b_z > 0` (and `0` if `b_z = 0`). -/
noncomputable def normQuery {k : ℕ} (hk : 0 < k) {Z : Type} [Fintype Z]
    (ε : ℝ) (Q : DMC (Fin k × Fin k) Z) (z : Z) (x : Fin k × Fin k) : ℝ :=
  if 0 < channelMinWeight hk Q z then
    (Q.trans x z / channelMinWeight hk Q z - 1) / (Real.exp ε - 1)
  else 0

lemma normQuery_mem_Icc {k : ℕ} (hk : 0 < k) {Z : Type} [Fintype Z]
    {ε : ℝ} (hε : 0 < ε) (Q : DMC (Fin k × Fin k) Z) (hldp : IsEpsLDP ε Q)
    (z : Z) (x : Fin k × Fin k) :
    0 ≤ normQuery hk ε Q z x ∧ normQuery hk ε Q z x ≤ 1 := by
  unfold normQuery
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  split_ifs with hb
  · have hle1 : 1 ≤ Q.trans x z / channelMinWeight hk Q z :=
      (one_le_div hb).mpr (channelMinWeight_le hk Q z x)
    -- Obtain x' achieving channelMinWeight
    obtain ⟨x', _, hx'⟩ := Finset.exists_mem_eq_inf'
      (⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k × Fin k)).Nonempty)
      (fun y => Q.trans y z)
    have hle_exp : Q.trans x z / channelMinWeight hk Q z ≤ Real.exp ε := by
      rw [div_le_iff₀ hb]
      have hldp' := hldp x x' z
      change Q.trans x z ≤ Real.exp ε * Q.trans x' z at hldp'
      have hbw : channelMinWeight hk Q z = Q.trans x' z := hx'
      rw [hbw]; exact hldp'
    exact ⟨div_nonneg (by linarith) hexp.le, (div_le_one hexp).mpr (by linarith)⟩
  · exact ⟨le_rfl, by norm_num⟩

/-- One-step reverse-KL bound for an `ε`-LDP channel. -/
lemma klNat_step_le {k n : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (N P : ProbDist (Fin k × Fin k))
    (t : Fin n) (u : U) (h : Fin t.1 → Z) :
    klNat (stepOutputDist proto N t u h) (stepOutputDist proto P t u h) ≤
      (Real.exp ε - 1) ^ 2 *
        ∑ z : Z, channelMinWeight hk (proto.channel t u h) z *
          (∑ x : Fin k × Fin k, (P.pmf x - N.pmf x) * normQuery hk ε (proto.channel t u h) z x) ^ 2 := by
  let Q := proto.channel t u h
  have hldp := proto.isLDP t u h
  have hchi := klNat_le_chiSq (stepOutputDist proto N t u h) (stepOutputDist proto P t u h)
    (stepOutputDist_absCont proto N P t u h)
  refine hchi.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  let b := channelMinWeight hk Q z
  have hb_nn : 0 ≤ b := channelMinWeight_nonneg hk Q z
  by_cases hb0 : b ≤ 0
  · have hb_eq : b = 0 := le_antisymm hb0 hb_nn
    -- Since b = 0, some x' has Q(z|x') = 0, so by LDP Q(z|x) = 0 for all x
    obtain ⟨x', _, hx'⟩ := Finset.exists_mem_eq_inf'
      (⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k × Fin k)).Nonempty)
      (fun y => Q.trans y z)
    have hQx' : Q.trans x' z = 0 := by change b = Q.trans x' z at hx'; linarith
    have hQall : ∀ x, Q.trans x z = 0 := fun x => by
      have h1 := hldp x x' z; rw [hQx', mul_zero] at h1
      exact le_antisymm h1 (Q.nonneg x z)
    have hPz0 : (stepOutputDist proto P t u h).pmf z = 0 := by simp [stepOutputDist, Q, hQall]
    change (if (stepOutputDist proto P t u h).pmf z ≤ 0 then 0 else _) ≤
      (Real.exp ε - 1) ^ 2 * (b * _)
    simp [hPz0, hb_eq]
  · have hb_pos : 0 < b := lt_of_not_ge hb0
    have hPz_ge : b ≤ (stepOutputDist proto P t u h).pmf z := by
      calc b = ∑ x : Fin k × Fin k, P.pmf x * b := by rw [← Finset.sum_mul, P.sum_one, one_mul]
        _ ≤ ∑ x : Fin k × Fin k, P.pmf x * Q.trans x z :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (channelMinWeight_le hk Q z x) (P.nonneg x)
    have hPz_pos : 0 < (stepOutputDist proto P t u h).pmf z := hb_pos.trans_le hPz_ge
    simp only [not_le.mpr hPz_pos, ↓reduceIte]
    have hexp_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
    have hdiff : (stepOutputDist proto N t u h).pmf z - (stepOutputDist proto P t u h).pmf z =
        -b * (Real.exp ε - 1) *
          ∑ x : Fin k × Fin k, (P.pmf x - N.pmf x) * normQuery hk ε Q z x := by
      have hQx (x : Fin k × Fin k) : Q.trans x z = b + b * (Real.exp ε - 1) * normQuery hk ε Q z x := by
        unfold normQuery
        change Q.trans x z = b + b * (Real.exp ε - 1) *
          (if 0 < b then (Q.trans x z / b - 1) / (Real.exp ε - 1) else 0)
        simp only [hb_pos, ↓reduceIte]
        field_simp [hb_pos.ne', hexp_ne]; ring
      simp only [stepOutputDist, Q]
      calc (∑ x, N.pmf x * Q.trans x z) - ∑ x, P.pmf x * Q.trans x z
          = ∑ x, (N.pmf x - P.pmf x) * Q.trans x z := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x, (N.pmf x - P.pmf x) * (b + b * (Real.exp ε - 1) * normQuery hk ε Q z x) := by
            refine Finset.sum_congr rfl fun x _ => by rw [hQx x]
        _ = b * (∑ x, N.pmf x - ∑ x, P.pmf x) -
              b * (Real.exp ε - 1) * ∑ x, (P.pmf x - N.pmf x) * normQuery hk ε Q z x := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = -b * (Real.exp ε - 1) * ∑ x, (P.pmf x - N.pmf x) * normQuery hk ε Q z x := by
            rw [N.sum_one, P.sum_one, sub_self, mul_zero, zero_sub]; ring
    rw [hdiff]
    have hsq : (-b * (Real.exp ε - 1) *
          ∑ x, (P.pmf x - N.pmf x) * normQuery hk ε Q z x) ^ 2 =
        b * (b * ((Real.exp ε - 1) ^ 2 *
          (∑ x, (P.pmf x - N.pmf x) * normQuery hk ε Q z x) ^ 2)) := by ring
    rw [hsq, div_le_iff₀ hPz_pos]
    have hnn : 0 ≤ b * ((Real.exp ε - 1) ^ 2 *
        (∑ x, (P.pmf x - N.pmf x) * normQuery hk ε Q z x) ^ 2) := by positivity
    calc b * (b * ((Real.exp ε - 1) ^ 2 *
            (∑ x, (P.pmf x - N.pmf x) * normQuery hk ε Q z x) ^ 2))
        ≤ (stepOutputDist proto P t u h).pmf z * (b * ((Real.exp ε - 1) ^ 2 *
            (∑ x, (P.pmf x - N.pmf x) * normQuery hk ε Q z x) ^ 2)) :=
          mul_le_mul_of_nonneg_right hPz_ge hnn
      _ = (Real.exp ε - 1) ^ 2 *
            (b * (∑ x, (P.pmf x - N.pmf x) * normQuery hk ε Q z x) ^ 2) *
              (stepOutputDist proto P t u h).pmf z := by ring

/-- **Lemma 1 (Reverse-KL Chain Rule for SI `ε`-LDP Protocols)**:
    For any SI `ε`-LDP protocol solving independence testing at distance `α`, any product null
    `N = a ⊗ b` and any alternative `P ∈ ℱ(k, α)`,
    `2/9 ≤ (e^ε - 1)² ∑_{t=1}^n E_{u, h ~ Π(N)} [∑_z b_z(u, h) ⟨P - N, f_z(u, h)⟩²]`.
    (Averaging over any finite coupled law on `(N, P)` immediately yields the expectation form.) -/
theorem reverse_kl_chain_rule {k n : ℕ} (hk : 0 < k) {α ε : ℝ} (hε : 0 < ε)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z)
    (hsol : SolvesIndependenceTesting proto α)
    (a b : ProbDist (Fin k)) (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P) :
    (2 / 9 : ℝ) ≤ (Real.exp ε - 1) ^ 2 *
      ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
        (prefixDist proto (a.prod b) t.1 t.2.le).pmf uh *
          ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
            (∑ x : Fin k × Fin k, (P.pmf x - (a.prod b).pmf x) *
              normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
  let N := a.prod b
  -- Step 1: TV(Π(N), Π(P)) ≥ 1/3
  have htv : (1 / 3 : ℝ) ≤ tvDistance (transcriptDist proto N) (transcriptDist proto P) := by
    have hN := hsol.1 a b
    have hP1 := hsol.2 P hP
    have hP0 : outputProb proto P false ≤ 1 / 3 := by
      have htot : outputProb proto P false + outputProb proto P true = 1 := by
        unfold outputProb
        rw [← Finset.sum_add_distrib]
        calc ∑ uz : U × (Fin n → Z),
              ((if proto.decide uz.1 uz.2 = false then (transcriptDist proto P).pmf uz else 0) +
                (if proto.decide uz.1 uz.2 = true then (transcriptDist proto P).pmf uz else 0))
            = ∑ uz : U × (Fin n → Z), (transcriptDist proto P).pmf uz := by
              refine Finset.sum_congr rfl fun uz _ => by cases proto.decide uz.1 uz.2 <;> simp
          _ = 1 := (transcriptDist proto P).sum_one
      linarith
    have hdiff : outputProb proto N false - outputProb proto P false ≤
        tvDistance (transcriptDist proto N) (transcriptDist proto P) := by
      -- For any event E, P(E) - Q(E) ≤ TV(P, Q)
      unfold outputProb tvDistance
      have h1 : (∑ uz : U × (Fin n → Z),
            if proto.decide uz.1 uz.2 = false then (transcriptDist proto N).pmf uz else 0) -
          (∑ uz : U × (Fin n → Z),
            if proto.decide uz.1 uz.2 = false then (transcriptDist proto P).pmf uz else 0) =
          ∑ uz ∈ Finset.univ.filter (fun uz : U × (Fin n → Z) => proto.decide uz.1 uz.2 = false),
            ((transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_sub_distrib]
      have h2 : ∑ uz ∈ Finset.univ.filter (fun uz : U × (Fin n → Z) => proto.decide uz.1 uz.2 = false),
            ((transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz) =
          -(∑ uz ∈ Finset.univ.filter (fun uz : U × (Fin n → Z) => ¬ proto.decide uz.1 uz.2 = false),
            ((transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz)) := by
        have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (U × (Fin n → Z)))
          (fun uz => proto.decide uz.1 uz.2 = false)
          (fun uz => (transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz)
        have hzero : ∑ uz : U × (Fin n → Z), ((transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz) = 0 := by
          rw [Finset.sum_sub_distrib, (transcriptDist proto N).sum_one, (transcriptDist proto P).sum_one, sub_self]
        linarith
      have h3 : 2 * (∑ uz ∈ Finset.univ.filter (fun uz : U × (Fin n → Z) => proto.decide uz.1 uz.2 = false),
            ((transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz)) ≤
          ∑ uz : U × (Fin n → Z), |(transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz| := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun uz : U × (Fin n → Z) => proto.decide uz.1 uz.2 = false)]
        have ha : ∑ uz ∈ Finset.univ.filter (fun uz : U × (Fin n → Z) => proto.decide uz.1 uz.2 = false),
              ((transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz) ≤
            ∑ uz ∈ Finset.univ.filter (fun uz : U × (Fin n → Z) => proto.decide uz.1 uz.2 = false),
              |(transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz| :=
          Finset.sum_le_sum fun uz _ => le_abs_self _
        have hb : -(∑ uz ∈ Finset.univ.filter (fun uz : U × (Fin n → Z) => ¬ proto.decide uz.1 uz.2 = false),
              ((transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz)) ≤
            ∑ uz ∈ Finset.univ.filter (fun uz : U × (Fin n → Z) => ¬ proto.decide uz.1 uz.2 = false),
              |(transcriptDist proto N).pmf uz - (transcriptDist proto P).pmf uz| := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun uz _ => neg_le_abs _
        linarith
      linarith
    linarith
  -- Step 2: Pinsker + KL chain rule + one-step χ² bound
  have hpinsker : (2 / 9 : ℝ) ≤ klNat (transcriptDist proto N) (transcriptDist proto P) := by
    have h1 := pinsker_nat (transcriptDist proto N) (transcriptDist proto P)
      (prefixDist_absCont proto N P n le_rfl)
    have h2 : (2 / 9 : ℝ) ≤ 2 * (tvDistance (transcriptDist proto N) (transcriptDist proto P)) ^ 2 := by
      nlinarith [tvDistance_nonneg (transcriptDist proto N) (transcriptDist proto P)]
    linarith
  simp only [transcriptDist] at hpinsker
  rw [klNat_prefixDist_chain_rule] at hpinsker
  refine hpinsker.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun uh _ => ?_
  have hstep := klNat_step_le hk hε proto N P t uh.1 uh.2
  have hpmf_nn : 0 ≤ (prefixDist proto N t.1 t.2.le).pmf uh := (prefixDist proto N t.1 t.2.le).nonneg uh
  calc (prefixDist proto N t.1 t.2.le).pmf uh *
        klNat (stepOutputDist proto N t uh.1 uh.2) (stepOutputDist proto P t uh.1 uh.2)
      ≤ (prefixDist proto N t.1 t.2.le).pmf uh * ((Real.exp ε - 1) ^ 2 *
          ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
            (∑ x : Fin k × Fin k, (P.pmf x - N.pmf x) *
              normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep hpmf_nn
    _ = (Real.exp ε - 1) ^ 2 * ((prefixDist proto N t.1 t.2.le).pmf uh *
          ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
            (∑ x : Fin k × Fin k, (P.pmf x - N.pmf x) *
              normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2) := by ring

/-- **Lemma 1 (Expectation Form)**: Averaging `reverse_kl_chain_rule` over any finite coupled
    law `μ` on pairs `(N_i, P_i) ∈ Prod_k × ℱ(k, α)` gives the exact expectation inequality
    of Lemma 1. -/
theorem reverse_kl_chain_rule_expectation {k n : ℕ} (hk : 0 < k) {α ε : ℝ} (hε : 0 < ε)
    {U Z ι : Type} [Fintype U] [Fintype Z] [Fintype ι]
    (proto : PublicCoinSIProtocol k n ε U Z)
    (hsol : SolvesIndependenceTesting proto α)
    (μ : ProbDist ι) (a b : ι → ProbDist (Fin k)) (P : ι → ProbDist (Fin k × Fin k))
    (hP : ∀ i : ι, 0 < μ.pmf i → AlternativeK k α (P i)) :
    (2 / 9 : ℝ) ≤ (Real.exp ε - 1) ^ 2 *
      ∑ t : Fin n, ∑ i : ι, μ.pmf i *
        ∑ uh : U × (Fin t.1 → Z),
          (prefixDist proto ((a i).prod (b i)) t.1 t.2.le).pmf uh *
            ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
              (∑ x : Fin k × Fin k, ((P i).pmf x - ((a i).prod (b i)).pmf x) *
                normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
  have hpoint (i : ι) :
      μ.pmf i * (2 / 9 : ℝ) ≤ μ.pmf i * ((Real.exp ε - 1) ^ 2 *
        ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
          (prefixDist proto ((a i).prod (b i)) t.1 t.2.le).pmf uh *
            ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
              (∑ x : Fin k × Fin k, ((P i).pmf x - ((a i).prod (b i)).pmf x) *
                normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2) := by
    by_cases hμ : 0 < μ.pmf i
    · exact mul_le_mul_of_nonneg_left
        (reverse_kl_chain_rule hk hε proto hsol (a i) (b i) (P i) (hP i hμ)) hμ.le
    · have h0 : μ.pmf i = 0 := le_antisymm (not_lt.mp hμ) (μ.nonneg i)
      simp [h0]
  calc (2 / 9 : ℝ)
      = ∑ i : ι, μ.pmf i * (2 / 9 : ℝ) := by rw [← Finset.sum_mul, μ.sum_one, one_mul]
    _ ≤ ∑ i : ι, μ.pmf i * ((Real.exp ε - 1) ^ 2 *
          ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
            (prefixDist proto ((a i).prod (b i)) t.1 t.2.le).pmf uh *
              ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                (∑ x : Fin k × Fin k, ((P i).pmf x - ((a i).prod (b i)).pmf x) *
                  normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2) :=
        Finset.sum_le_sum fun i _ => hpoint i
    _ = (Real.exp ε - 1) ^ 2 *
          ∑ t : Fin n, ∑ i : ι, μ.pmf i *
            ∑ uh : U × (Fin t.1 → Z),
              (prefixDist proto ((a i).prod (b i)) t.1 t.2.le).pmf uh *
                ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                  (∑ x : Fin k × Fin k, ((P i).pmf x - ((a i).prod (b i)).pmf x) *
                    normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun uh _ => ?_
        refine Finset.sum_congr rfl fun z _ => by ring

end InfoTheory.PaperProofs.LdpIndependenceInteractivity

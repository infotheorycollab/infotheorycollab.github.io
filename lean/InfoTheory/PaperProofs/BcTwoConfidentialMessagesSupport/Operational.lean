import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Regions
import InfoTheory.Bridge.MrsGerber

/-!
Block codes with stochastic encoders for two confidential messages, achievability exactly as in
Liu, Maric, Spasojevic, Yates, equations (3)-(5), and the converse to the block form of the inner
region.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge Filter Topology

variable {X Y₁ Y₂ T S₁ S₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype T] [Fintype S₁]
  [Fintype S₂]

/-- `n` memoryless uses of a broadcast channel. -/
def blockBC (W : BroadcastChannel X Y₁ Y₂) (n : ℕ) :
    BroadcastChannel (Fin n → X) (Fin n → Y₁) (Fin n → Y₂) where
  trans := fun x y => ∏ i, W.trans (x i) (y.1 i, y.2 i)
  nonneg := fun x y => Finset.prod_nonneg fun i _ => W.nonneg _ _
  sum_one := fun x => by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Y₁) (fun _ => Y₂)).sum_comp]
    exact (W.power n).sum_one x

lemma marg1_blockBC (W : BroadcastChannel X Y₁ Y₂) (n : ℕ) :
    marg1 (blockBC W n) = (marg1 W).power n := by
  classical
  have : (marg1 (blockBC W n)).trans = ((marg1 W).power n).trans := by
    funext x y
    exact (Fintype.prod_sum fun i z => W.trans (x i) (y i, z)).symm
  cases h : marg1 (blockBC W n); cases h' : (marg1 W).power n
  rw [h, h'] at this; subst this; rfl

lemma marg2_blockBC (W : BroadcastChannel X Y₁ Y₂) (n : ℕ) :
    marg2 (blockBC W n) = (marg2 W).power n := by
  classical
  have : (marg2 (blockBC W n)).trans = ((marg2 W).power n).trans := by
    funext x y
    exact (Fintype.prod_sum fun i z => W.trans (x i) (z, y i)).symm
  cases h : marg2 (blockBC W n); cases h' : (marg2 W).power n
  rw [h, h'] at this; subst this; rfl

/-- A code for one use of a channel with input alphabet `T`: a stochastic encoder and one decoder
per receiver. A blocklength-`n` code for `W` is a code for `blockBC W n`. -/
structure Code (T S₁ S₂ : Type) [Fintype T] (M₁ M₂ : ℕ) where
  /-- stochastic encoder -/
  enc : DMC (Fin M₁ × Fin M₂) T
  /-- decoder of receiver 1 -/
  dec₁ : S₁ → Fin M₁
  /-- decoder of receiver 2 -/
  dec₂ : S₂ → Fin M₂

/-- Joint law of the two uniform independent messages and the two channel outputs. -/
def codeLaw (C : BroadcastChannel T S₁ S₂) {M₁ M₂ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂)
    (c : Code T S₁ S₂ M₁ M₂) : ProbDist ((Fin M₁ × Fin M₂) × (S₁ × S₂)) where
  pmf := fun t => ((M₁ : ℝ) * M₂)⁻¹ * ∑ x, c.enc.trans t.1 x * C.trans x t.2
  nonneg := fun t => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => mul_nonneg (c.enc.nonneg _ _) (C.nonneg _ _))
  sum_one := by
    have a : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
    have b : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂.ne'
    have e : ∀ m, ∑ s, ∑ x, c.enc.trans m x * C.trans x s = 1 := by
      intro m
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, C.sum_one, mul_one, c.enc.sum_one]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp

section CodeQuantities
variable (C : BroadcastChannel T S₁ S₂) {M₁ M₂ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂)
  (c : Code T S₁ S₂ M₁ M₂)

/-- Average error probability of receiver 1. -/
def errProb₁ : ℝ := estErrorProb ((codeLaw C h₁ h₂ c).map fun t => (t.1.1, t.2.1)) c.dec₁
/-- Average error probability of receiver 2. -/
def errProb₂ : ℝ := estErrorProb ((codeLaw C h₁ h₂ c).map fun t => (t.1.2, t.2.2)) c.dec₂
/-- Equivocation `H(M₁|Y₂)` of the first message at receiver 2. -/
def equiv₁ : ℝ := condEntropy ((codeLaw C h₁ h₂ c).map fun t => (t.1.1, t.2.2))
/-- Equivocation `H(M₂|Y₁)` of the second message at receiver 1. -/
def equiv₂ : ℝ := condEntropy ((codeLaw C h₁ h₂ c).map fun t => (t.1.2, t.2.1))
/-- Leakage `I(M₁;Y₂)`. -/
def leak₁ : ℝ := mutualInfo ((codeLaw C h₁ h₂ c).map fun t => (t.1.1, t.2.2))
/-- Leakage `I(M₂;Y₁)`. -/
def leak₂ : ℝ := mutualInfo ((codeLaw C h₁ h₂ c).map fun t => (t.1.2, t.2.1))

end CodeQuantities

/-- There is a code for `C` with `M_t ≥ 2^{ρ_t}`, error probabilities at most `ε` and
`ρ_t - H(M_t|other output) ≤ η`. -/
def GoodCode (C : BroadcastChannel T S₁ S₂) (ρ₁ ρ₂ ε η : ℝ) : Prop :=
  ∃ (M₁ M₂ : ℕ) (h₁ : 0 < M₁) (h₂ : 0 < M₂) (c : Code T S₁ S₂ M₁ M₂),
    (2 : ℝ) ^ ρ₁ ≤ M₁ ∧ (2 : ℝ) ^ ρ₂ ≤ M₂ ∧ errProb₁ C h₁ h₂ c ≤ ε ∧ errProb₂ C h₁ h₂ c ≤ ε ∧
    ρ₁ - equiv₁ C h₁ h₂ c ≤ η ∧ ρ₂ - equiv₂ C h₁ h₂ c ≤ η

/-- Achievability, Liu et al. (3)-(5): for every `ε > 0` there is a blocklength and a code. -/
def Achievable (W : BroadcastChannel X Y₁ Y₂) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
    GoodCode (blockBC W n) (n * R.1) (n * R.2) ε (n * ε)

/-- The secrecy capacity region: closure of the achievable rate pairs. -/
def secrecyCapacity (W : BroadcastChannel X Y₁ Y₂) : Set (ℝ × ℝ) := closure {R | Achievable W R}

/-- Achievability with the leakage criterion `I(M_t; other output) ≤ n ε`. -/
def LeakAchievable (W : BroadcastChannel X Y₁ Y₂) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
    ∃ (M₁ M₂ : ℕ) (h₁ : 0 < M₁) (h₂ : 0 < M₂)
      (c : Code (Fin n → X) (Fin n → Y₁) (Fin n → Y₂) M₁ M₂),
    (2 : ℝ) ^ (n * R.1) ≤ M₁ ∧ (2 : ℝ) ^ (n * R.2) ≤ M₂ ∧
    errProb₁ (blockBC W n) h₁ h₂ c ≤ ε ∧ errProb₂ (blockBC W n) h₁ h₂ c ≤ ε ∧
    leak₁ (blockBC W n) h₁ h₂ c ≤ n * ε ∧ leak₂ (blockBC W n) h₁ h₂ c ≤ n * ε

/-! ### Entropy facts about a code -/

lemma condEntropy_map {Ω C C' : Type} [Fintype Ω] [Fintype C] [Fintype C'] (J : ProbDist Ω)
    (f : Ω → C) (g : Ω → C') :
    condEntropy (J.map fun t => (f t, g t)) = Hf J (fun t => (f t, g t)) - Hf J g := by
  unfold condEntropy Hf; rw [snd_eq_map, map_comp_eq]; rfl

lemma Hf_le {Ω C C' : Type} [Fintype Ω] [Fintype C] [Fintype C'] (J : ProbDist Ω) (f : Ω → C)
    (g : C → C') : Hf J (fun t => g (f t)) ≤ Hf J f := by
  unfold Hf
  have := shannonEntropy_map_le g (J.map f)
  rwa [map_comp_eq] at this

section
variable (C : BroadcastChannel T S₁ S₂) {M₁ M₂ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂)
  (c : Code T S₁ S₂ M₁ M₂)

lemma codeLaw_msg : (codeLaw C h₁ h₂ c).map (fun t => t.1) =
    { pmf := fun _ => ((M₁ : ℝ) * M₂)⁻¹
      nonneg := fun _ => by positivity
      sum_one := by
        have a : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
        have b : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂.ne'
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fin, Nat.cast_mul]
        field_simp } := by
  classical
  refine ProbDist_ext fun m => ?_
  simp only [ProbDist.map, codeLaw]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m (by intro b _ hb; simp [hb]) (by simp)]
  simp only [if_true, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, C.sum_one, mul_one, c.enc.sum_one]

lemma Hf_msg1 : Hf (codeLaw C h₁ h₂ c) (fun t => t.1.1) = log2 M₁ := by
  classical
  have a : (0 : ℝ) < M₁ := Nat.cast_pos.mpr h₁
  have b : (0 : ℝ) < M₂ := Nat.cast_pos.mpr h₂
  have := Hf_map (codeLaw C h₁ h₂ c) (fun t => t.1) (fun m : Fin M₁ × Fin M₂ => m.1)
  change _ = Hf (codeLaw C h₁ h₂ c) (fun t => t.1.1) at this
  rw [← this, codeLaw_msg, Hf_table _ _ (fun _ => ((M₁ : ℝ))⁻¹)]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    rw [negPLogP_eq_mul (by positivity)]
    unfold log2; rw [Real.log_inv]; field_simp
  · intro m
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m (by intro b _ hb; simp [hb]) (by simp)]
    simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    field_simp

lemma Hf_msg2 : Hf (codeLaw C h₁ h₂ c) (fun t => t.1.2) = log2 M₂ := by
  classical
  have a : (0 : ℝ) < M₁ := Nat.cast_pos.mpr h₁
  have b : (0 : ℝ) < M₂ := Nat.cast_pos.mpr h₂
  have := Hf_map (codeLaw C h₁ h₂ c) (fun t => t.1) (fun m : Fin M₁ × Fin M₂ => m.2)
  change _ = Hf (codeLaw C h₁ h₂ c) (fun t => t.1.2) at this
  rw [← this, codeLaw_msg, Hf_table _ _ (fun _ => ((M₂ : ℝ))⁻¹)]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    rw [negPLogP_eq_mul (by positivity)]
    unfold log2; rw [Real.log_inv]; field_simp
  · intro m
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single m (by intro b _ hb; simp [hb]) (by simp)]
    simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    field_simp

/-- The leakage criterion implies the equivocation criterion of Liu et al. -/
lemma equiv_of_leak {ρ₁ ρ₂ : ℝ} (k₁ : (2 : ℝ) ^ ρ₁ ≤ M₁) (k₂ : (2 : ℝ) ^ ρ₂ ≤ M₂) :
    ρ₁ - equiv₁ C h₁ h₂ c ≤ leak₁ C h₁ h₂ c ∧ ρ₂ - equiv₂ C h₁ h₂ c ≤ leak₂ C h₁ h₂ c := by
  have lg : ∀ {ρ : ℝ} {M : ℕ}, 0 < M → (2 : ℝ) ^ ρ ≤ M → ρ ≤ log2 M := by
    intro ρ M hM h
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold log2
    rw [le_div_iff₀ l2, ← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) h
  constructor
  · have e : leak₁ C h₁ h₂ c = _ := minf_eq (codeLaw C h₁ h₂ c) (fun t => t.1.1) (fun t => t.2.2)
    rw [e, Hf_msg1, equiv₁, condEntropy_map]
    linarith [lg h₁ k₁]
  · have e : leak₂ C h₁ h₂ c = _ := minf_eq (codeLaw C h₁ h₂ c) (fun t => t.1.2) (fun t => t.2.1)
    rw [e, Hf_msg2, equiv₂, condEntropy_map]
    linarith [lg h₂ k₂]

/-- Table of a code. -/
def codeTab : Fin M₁ → Fin M₂ → T → ℝ := fun a b x => ((M₁ : ℝ) * M₂)⁻¹ * c.enc.trans (a, b) x

/-- The auxiliary law `(∅, M₁, M₂, Xⁿ)` of a code. -/
def codeAux : ProbDist (Unit × Fin M₁ × Fin M₂ × T) where
  pmf := fun t => codeTab c t.2.1 t.2.2.1 t.2.2.2
  nonneg := fun t => mul_nonneg (by positivity) (c.enc.nonneg _ _)
  sum_one := by
    have a : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
    have b : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂.ne'
    simp only [Fintype.sum_prod_type, codeTab, ← Finset.mul_sum, c.enc.sum_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Fintype.card_unit, mul_one, Nat.cast_one,
      one_mul]
    field_simp

lemma codeLaw_eq : codeLaw C h₁ h₂ c =
    (law1 (codeAux h₁ h₂ c) C).map (fun t => ((t.2.1, t.2.2.1), t.2.2.2.2)) := by
  classical
  refine ProbDist_ext fun ⟨⟨a, b⟩, s⟩ => ?_
  simp only [ProbDist.map, law1, codeLaw, codeAux, codeTab, Fintype.sum_prod_type (α₁ := Unit),
    Finset.univ_unique, Finset.sum_singleton]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a (by
    intro b _ hb; exact Finset.sum_eq_zero fun x _ => by simp [hb]) (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single b (by
    intro b _ hb; exact Finset.sum_eq_zero fun x _ => by simp [hb]) (by simp),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_assoc]

/-- The inner rates of a code, bounded below by equivocation minus decoding uncertainty. -/
lemma rate_code :
    equiv₁ C h₁ h₂ c - condEntropy ((codeLaw C h₁ h₂ c).map fun t => (t.1.1, t.2.1))
      - condEntropy ((codeLaw C h₁ h₂ c).map fun t => (t.1.2, t.2.2)) ≤
      rate1 (marg1 C) (marg2 C) (codeTab c) ∧
    equiv₂ C h₁ h₂ c - condEntropy ((codeLaw C h₁ h₂ c).map fun t => (t.1.2, t.2.2))
      - condEntropy ((codeLaw C h₁ h₂ c).map fun t => (t.1.1, t.2.1)) ≤
      rate2 (marg1 C) (marg2 C) (codeTab c) := by
  obtain ⟨v1, v2, _⟩ := law_values (codeAux h₁ h₂ c) C
  have hs : ∀ F : (Fin M₁ → Fin M₂ → T → ℝ) → ℝ,
      ∑ u, F (tab (codeAux h₁ h₂ c) u) = F (codeTab c) := fun F => by
    simp only [Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [hs] at v1 v2
  rw [← v1, ← v2]
  unfold equiv₁ equiv₂
  simp only [condEntropy_map, iV1Y1, iV1V2, iV1Y2c, iV2Y2, iV2Y1c, cmi_eq]
  rw [codeLaw_eq]
  simp only [Hf_map]
  set J := law1 (codeAux h₁ h₂ c) C
  have g1 := Hf_le J (fun t => (t.2.1, t.2.2.1, t.2.2.2.2.2)) (fun p => (p.1, p.2.2))
  have g2 := Hf_le J (fun t => (t.2.1, t.2.2.1, t.2.2.2.2.1)) (fun p => (p.2.1, p.2.2))
  dsimp only at g1 g2
  have c1 : Hf J (fun t => (t.2.2.2.2.1, t.1)) = Hf J (fun t => t.2.2.2.2.1) :=
    Hf_congr _ _ _ (by intro s t; simp)
  have c2 : Hf J (fun t => (t.2.1, t.2.2.2.2.1, t.1)) = Hf J (fun t => (t.2.1, t.2.2.2.2.1)) :=
    Hf_congr _ _ _ (by intro s t; simp)
  have c3 : Hf J (fun t => (t.2.1, t.2.2.1, t.1)) = Hf J (fun t => (t.2.1, t.2.2.1, t.1)) := rfl
  have c4 : Hf J (fun t => (t.2.2.2.2.2, t.2.2.1, t.1)) = Hf J (fun t => (t.2.2.1, t.2.2.2.2.2)) :=
    Hf_congr _ _ _ (by intro s t; simp; tauto)
  have c5 : Hf J (fun t => (t.2.1, t.2.2.2.2.2, t.2.2.1, t.1)) =
      Hf J (fun t => (t.2.1, t.2.2.1, t.2.2.2.2.2)) := Hf_congr _ _ _ (by intro s t; simp; tauto)
  have c6 : Hf J (fun t => (t.2.2.2.2.2, t.1)) = Hf J (fun t => t.2.2.2.2.2) :=
    Hf_congr _ _ _ (by intro s t; simp)
  have c7 : Hf J (fun t => (t.2.2.1, t.2.2.2.2.2, t.1)) = Hf J (fun t => (t.2.2.1, t.2.2.2.2.2)) :=
    Hf_congr _ _ _ (by intro s t; simp)
  have c8 : Hf J (fun t => (t.2.2.2.2.1, t.2.1, t.1)) = Hf J (fun t => (t.2.1, t.2.2.2.2.1)) :=
    Hf_congr _ _ _ (by intro s t; simp; tauto)
  have c9 : Hf J (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.1, t.1)) =
      Hf J (fun t => (t.2.1, t.2.2.1, t.2.2.2.2.1)) := Hf_congr _ _ _ (by intro s t; simp; tauto)
  have c10 : Hf J (fun t => (t.2.2.1, t.2.1, t.1)) = Hf J (fun t => (t.2.1, t.2.2.1, t.1)) :=
    Hf_congr _ _ _ (by intro s t; simp; tauto)
  rw [c1, c2, c4, c5, c6, c7, c8, c9, c10]
  simp only [Function.comp_def]
  constructor <;> linarith

end

/-! ### Fano -/

/-- Conditional entropy of a uniform message given a finite observation, from the error
probability only. -/
lemma fano_uniform {Ω S : Type} [Fintype Ω] [Fintype S] [Nonempty S] {M : ℕ} (J : ProbDist Ω)
    (f : Ω → Fin M) (g : Ω → S) (hM : 0 < M) (hu : Hf J f = log2 M) (d : S → Fin M) {ε : ℝ}
    (he : estErrorProb (J.map fun t => (f t, g t)) d ≤ ε) (hε : ε ≤ 1 / 2) :
    condEntropy (J.map fun t => (f t, g t)) ≤
      binaryEntropy ε + 2 * ε * (log2 (Fintype.card S) + 1) := by
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set Q := J.map fun t => (f t, g t)
  set p := estErrorProb Q d
  have p0 : 0 ≤ p := estErrorProb_nonneg Q d
  have hf := fano_inequality_card Q d
  rw [Fintype.card_fin] at hf
  have hmono : binaryEntropy p ≤ binaryEntropy ε := by
    have eq : ∀ x, 0 ≤ x → x ≤ 1 → binaryEntropy x = Real.binEntropy x / Real.log 2 := fun x h0 h1 =>
      InfoTheory.Known.binaryEntropy_eq_binEntropy h0 h1
    rw [eq p p0 (by linarith), eq ε (p0.trans he) (by linarith)]
    refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by norm_num at hε ⊢; linarith⟩
      ⟨p0.trans he, by norm_num at hε ⊢; linarith⟩ he
  have h1 : binaryEntropy ε ≤ 1 := InfoTheory.Known.binaryEntropy_le_one (p0.trans he) (by linarith)
  have hs : Hf J g ≤ log2 (Fintype.card S) := shannonEntropy_le_log2_card _
  have hc : condEntropy Q = Hf J (fun t => (f t, g t)) - Hf J g := condEntropy_map J f g
  have hle : Hf J f ≤ Hf J (fun t => (f t, g t)) := Hf_le J (fun t => (f t, g t)) Prod.fst
  have L0 : 0 ≤ log2 (M : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_natCast_nonneg M) (Real.log_nonneg (by norm_num))
  have hpL : p * log2 M ≤ ε * log2 M := mul_le_mul_of_nonneg_right he L0
  have hhalf : ε * log2 M ≤ 1 / 2 * log2 M := mul_le_mul_of_nonneg_right hε L0
  have hL : log2 (M : ℝ) ≤ 2 * (log2 (Fintype.card S) + 1) := by linarith
  have := mul_le_mul_of_nonneg_left hL (p0.trans he)
  linarith

end InfoTheory.PaperProofs.BcTwoConfidentialMessages

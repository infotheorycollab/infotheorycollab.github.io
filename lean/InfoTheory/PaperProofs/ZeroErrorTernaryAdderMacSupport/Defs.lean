import InfoTheory.Core.Entropy

/-!
# Core Definitions for the Zero-Error Ternary Adder MAC

Formalizes the foundational objects of Section II of
"Two-Sided Bounds and Small-Blocklength Optima for the Zero-Error Ternary Adder Channel":
- Uniquely decodable (UD) code pairs `IsUD q n A B` for alphabet `{0, ..., q-1}`
- Difference criterion `(A - A) ∩ (B - B) = {0}` and basic invariances (symmetry, subset,
  Cartesian power, second-user reflection)
- Maximum UD product `maxUDProduct q n` (`M_q(n)`) and zero-error sum capacity
  `zeroErrorSumCap q` (`C_0^{(q)}`)
- Vanishing-error ternary sum capacity `Csh3 = log₂(2 + 2√2)`, `aStar = √2 - 1`,
  and the auxiliary function `F_func r = h₂(r) + 3/2 - r/2`
- The parametric unbalanced binary corner hypothesis `HasBinaryCornerBound β₀`
  (instantiated by Austrin–Kaski–Koivisto–Nederlof 2018 at `β₀ = 0.4228`).
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac

/-- A pair `(A, B)` of nonempty subsets of `{0, ..., q-1}^n` is uniquely decodable (UD)
    for the `q`-ary adder MAC if distinct pairs yield distinct coordinatewise integer sums. -/
def IsUD (q n : ℕ) (A B : Finset (Fin n → Fin q)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
  ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
    (∀ i : Fin n, (a₁ i).val + (b₁ i).val = (a₂ i).val + (b₂ i).val) →
    a₁ = a₂ ∧ b₁ = b₂

instance (q n : ℕ) (A B : Finset (Fin n → Fin q)) : Decidable (IsUD q n A B) := by
  unfold IsUD
  infer_instance

/-- Difference criterion: `(A, B)` is UD iff `a₁ - a₂ = b₂ - b₁` (in `ℤ^n`) forces `a₁ = a₂` and `b₁ = b₂`. -/
lemma isUD_iff_diff {q n : ℕ} {A B : Finset (Fin n → Fin q)} :
    IsUD q n A B ↔
      A.Nonempty ∧ B.Nonempty ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
        (∀ i : Fin n, ((a₁ i).val : ℤ) - (a₂ i).val = ((b₂ i).val : ℤ) - (b₁ i).val) →
        a₁ = a₂ ∧ b₁ = b₂ := by
  unfold IsUD
  constructor <;> rintro ⟨hA, hB, h⟩ <;> refine ⟨hA, hB, fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq => ?_⟩
  · exact h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ (fun i => by have := heq i; omega)
  · exact h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ (fun i => by have := heq i; omega)

lemma IsUD.symm {q n : ℕ} {A B : Finset (Fin n → Fin q)} (h : IsUD q n A B) :
    IsUD q n B A := by
  rcases h with ⟨hA, hB, hUD⟩
  refine ⟨hB, hA, fun b₁ hb₁ b₂ hb₂ a₁ ha₁ a₂ ha₂ heq => ?_⟩
  have := hUD a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ (fun i => by have := heq i; omega)
  exact ⟨this.2, this.1⟩

lemma IsUD.mono {q n : ℕ} {A B A' B' : Finset (Fin n → Fin q)}
    (h : IsUD q n A B) (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hSA : A' ⊆ A) (hSB : B' ⊆ B) : IsUD q n A' B' :=
  ⟨hA', hB', fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq =>
    h.2.2 a₁ (hSA ha₁) a₂ (hSA ha₂) b₁ (hSB hb₁) b₂ (hSB hb₂) heq⟩

/-- Reflection of the second user `b ↦ (q-1) - b` preserves unique decodability
    (`a + (q-1) - b = a' + (q-1) - b'` iff `a + b' = a' + b`). -/
lemma isUD_flip_snd {q n : ℕ} {A B : Finset (Fin n → Fin q)} (h : IsUD q n A B) :
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
      (∀ i : Fin n, (a₁ i).val + (q - 1 - (b₁ i).val) = (a₂ i).val + (q - 1 - (b₂ i).val)) →
      a₁ = a₂ ∧ b₁ = b₂ := by
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  have h' : ∀ i : Fin n, (a₁ i).val + (b₂ i).val = (a₂ i).val + (b₁ i).val := by
    intro i
    have hi := heq i
    have hb1 : (b₁ i).val ≤ q - 1 := Nat.le_sub_one_of_lt (b₁ i).isLt
    have hb2 : (b₂ i).val ≤ q - 1 := Nat.le_sub_one_of_lt (b₂ i).isLt
    omega
  have := h.2.2 a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ h'
  exact ⟨this.1, this.2.symm⟩

/-- For any `q ≥ 1` and `n ≥ 1`, there exists at least a trivial UD pair `({0}, {0})`. -/
lemma exists_isUD {q n : ℕ} (hq : 1 ≤ q) :
    ∃ A B : Finset (Fin n → Fin q), IsUD q n A B := by
  let z : Fin n → Fin q := fun _ => ⟨0, hq⟩
  refine ⟨{z}, {z}, Finset.singleton_nonempty z, Finset.singleton_nonempty z, ?_⟩
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ _
  simp only [Finset.mem_singleton] at ha₁ ha₂ hb₁ hb₂
  exact ⟨ha₁.trans ha₂.symm, hb₁.trans hb₂.symm⟩

/-- Every UD pair of length `n` over `{0, ..., q-1}` has `|A| * |B| ≤ (2q - 1)^n`
    (in particular `≤ q^(2n)`). -/
lemma card_mul_le_of_isUD {q n : ℕ} {A B : Finset (Fin n → Fin q)} (_h : IsUD q n A B) :
    A.card * B.card ≤ (q ^ n) * (q ^ n) := by
  have hA : A.card ≤ q ^ n := by
    calc A.card ≤ Fintype.card (Fin n → Fin q) := Finset.card_le_univ A
      _ = q ^ n := by simp
  have hB : B.card ≤ q ^ n := by
    calc B.card ≤ Fintype.card (Fin n → Fin q) := Finset.card_le_univ B
      _ = q ^ n := by simp
  exact Nat.mul_le_mul hA hB

/-- Maximum UD product `M_q(n) = max { |A| · |B| : (A, B) ⊆ {0, ..., q-1}^n is UD }`. -/
noncomputable def maxUDProduct (q n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ A B : Finset (Fin n → Fin q), IsUD q n A B ∧ A.card * B.card = k }

lemma maxUDProduct_bddAbove (q n : ℕ) :
    BddAbove { k : ℕ | ∃ A B : Finset (Fin n → Fin q), IsUD q n A B ∧ A.card * B.card = k } :=
  ⟨q ^ n * q ^ n, by rintro k ⟨A, B, h, rfl⟩; exact card_mul_le_of_isUD h⟩

lemma card_mul_le_maxUDProduct {q n : ℕ} {A B : Finset (Fin n → Fin q)} (h : IsUD q n A B) :
    A.card * B.card ≤ maxUDProduct q n :=
  le_csSup (maxUDProduct_bddAbove q n) ⟨A, B, h, rfl⟩

lemma maxUDProduct_le_iff {q n M : ℕ} (hq : 1 ≤ q) :
    maxUDProduct q n ≤ M ↔ ∀ A B : Finset (Fin n → Fin q), IsUD q n A B → A.card * B.card ≤ M := by
  constructor
  · intro hM A B hUD
    exact (card_mul_le_maxUDProduct hUD).trans hM
  · intro h
    obtain ⟨A₀, B₀, h₀⟩ := exists_isUD (n := n) hq
    exact csSup_le ⟨A₀.card * B₀.card, A₀, B₀, h₀, rfl⟩ (by rintro k ⟨A, B, hUD, rfl⟩; exact h A B hUD)

lemma exists_attaining_maxUDProduct {q n : ℕ} (hq : 1 ≤ q) :
    ∃ A B : Finset (Fin n → Fin q), IsUD q n A B ∧ A.card * B.card = maxUDProduct q n := by
  obtain ⟨A₀, B₀, h₀⟩ := exists_isUD (n := n) hq
  have hne : { k : ℕ | ∃ A B : Finset (Fin n → Fin q), IsUD q n A B ∧ A.card * B.card = k }.Nonempty :=
    ⟨A₀.card * B₀.card, A₀, B₀, h₀, rfl⟩
  exact Nat.sSup_mem hne (maxUDProduct_bddAbove q n)

lemma maxUDProduct_pos {q n : ℕ} (hq : 1 ≤ q) : 0 < maxUDProduct q n := by
  obtain ⟨A, B, h, heq⟩ := exists_attaining_maxUDProduct (n := n) hq
  rw [← heq]
  exact Nat.mul_pos h.1.card_pos h.2.1.card_pos

/-- Zero-error sum capacity `C_0^{(q)} = sup_{n ≥ 1} (log₂ M_q(n)) / n`. -/
noncomputable def zeroErrorSumCap (q : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = log2 (maxUDProduct q n : ℝ) / (n : ℝ) }

lemma zeroErrorSumCap_bddAbove {q : ℕ} (hq : 1 ≤ q) :
    BddAbove { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = log2 (maxUDProduct q n : ℝ) / (n : ℝ) } := by
  refine ⟨2 * log2 (q : ℝ), ?_⟩
  rintro r ⟨n, hn, rfl⟩
  have hM : (maxUDProduct q n : ℝ) ≤ ((q : ℝ) ^ n) ^ 2 := by
    have hle : maxUDProduct q n ≤ q ^ n * q ^ n :=
      (maxUDProduct_le_iff hq).mpr (fun _ _ h => card_mul_le_of_isUD h)
    exact_mod_cast hle.trans (by ring_nf; rfl)
  have hMpos : (0 : ℝ) < (maxUDProduct q n : ℝ) := Nat.cast_pos.mpr (maxUDProduct_pos hq)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hn_pos]
  unfold log2
  have h1 : Real.log (maxUDProduct q n : ℝ) ≤ Real.log (((q : ℝ) ^ n) ^ 2) :=
    Real.log_le_log hMpos hM
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_le_iff₀ hlog2_pos]
  have h2 : 2 * (Real.log (q : ℝ) / Real.log 2) * (n : ℝ) * Real.log 2 =
      2 * ((n : ℝ) * Real.log (q : ℝ)) := by
    field_simp
  rw [h2]
  push_cast at h1
  linarith

lemma log2_card_mul_div_le_zeroErrorSumCap {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    {A B : Finset (Fin n → Fin q)} (h : IsUD q n A B) :
    log2 ((A.card * B.card : ℕ) : ℝ) / (n : ℝ) ≤ zeroErrorSumCap q := by
  have hM := card_mul_le_maxUDProduct h
  have hpos : (0 : ℝ) < ((A.card * B.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos h.1.card_pos h.2.1.card_pos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : log2 ((A.card * B.card : ℕ) : ℝ) / (n : ℝ) ≤ log2 (maxUDProduct q n : ℝ) / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ hn_pos.le
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos (Nat.cast_le.mpr hM)) hlog2_pos.le
  exact hle.trans (le_csSup (zeroErrorSumCap_bddAbove hq) ⟨n, hn, rfl⟩)

lemma zeroErrorSumCap_le_of_forall {q : ℕ} (hq : 1 ≤ q) {U : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ∀ A B : Finset (Fin n → Fin q), IsUD q n A B →
      log2 ((A.card * B.card : ℕ) : ℝ) ≤ U * (n : ℝ)) :
    zeroErrorSumCap q ≤ U := by
  apply csSup_le
  · exact ⟨log2 (maxUDProduct q 1 : ℝ) / 1, 1, le_rfl, rfl⟩
  · rintro r ⟨n, hn, rfl⟩
    obtain ⟨A, B, hUD, heq⟩ := exists_attaining_maxUDProduct (n := n) hq
    rw [← heq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (div_le_iff₀ hn_pos).mpr (h n hn A B hUD)

/-- Cartesian power of a code pair `(A, B)` of length `n` repeated `N` times has length `N * n`,
    is UD, and has cardinality `|A|^N * |B|^N`. -/
lemma exists_isUD_pow {q n : ℕ} {A B : Finset (Fin n → Fin q)} (h : IsUD q n A B) (N : ℕ) :
    ∃ A' B' : Finset (Fin (N * n) → Fin q),
      IsUD q (N * n) A' B' ∧ A'.card = A.card ^ N ∧ B'.card = B.card ^ N := by
  classical
  -- Equivalence `Fin (N * n) ≃ Fin N × Fin n`
  let e : Fin (N * n) ≃ Fin N × Fin n := finProdFinEquiv.symm
  let lift : (Fin N → (Fin n → Fin q)) ↪ (Fin (N * n) → Fin q) :=
    ⟨fun f k => f (e k).1 (e k).2, by
      intro f g hfg
      funext i j
      have := congr_fun hfg (e.symm (i, j))
      simpa using this⟩
  let A_tup : Finset (Fin N → (Fin n → Fin q)) := Fintype.piFinset (fun _ : Fin N => A)
  let B_tup : Finset (Fin N → (Fin n → Fin q)) := Fintype.piFinset (fun _ : Fin N => B)
  refine ⟨A_tup.map lift, B_tup.map lift, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨a₀, ha₀⟩ := h.1
      exact ⟨lift (fun _ => a₀), Finset.mem_map.mpr ⟨fun _ => a₀,
        Fintype.mem_piFinset.mpr (fun _ => ha₀), rfl⟩⟩
    · obtain ⟨b₀, hb₀⟩ := h.2.1
      exact ⟨lift (fun _ => b₀), Finset.mem_map.mpr ⟨fun _ => b₀,
        Fintype.mem_piFinset.mpr (fun _ => hb₀), rfl⟩⟩
    · intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
      rcases Finset.mem_map.mp ha₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_map.mp ha₂ with ⟨f₂, hf₂, rfl⟩
      rcases Finset.mem_map.mp hb₁ with ⟨g₁, hg₁, rfl⟩
      rcases Finset.mem_map.mp hb₂ with ⟨g₂, hg₂, rfl⟩
      rw [Fintype.mem_piFinset] at hf₁ hf₂ hg₁ hg₂
      have hfg : ∀ r : Fin N, f₁ r = f₂ r ∧ g₁ r = g₂ r := fun r =>
        h.2.2 (f₁ r) (hf₁ r) (f₂ r) (hf₂ r) (g₁ r) (hg₁ r) (g₂ r) (hg₂ r) (fun j => by
          have h1 := heq (e.symm (r, j))
          change (f₁ (e (e.symm (r, j))).1 (e (e.symm (r, j))).2).val +
              (g₁ (e (e.symm (r, j))).1 (e (e.symm (r, j))).2).val =
            (f₂ (e (e.symm (r, j))).1 (e (e.symm (r, j))).2).val +
              (g₂ (e (e.symm (r, j))).1 (e (e.symm (r, j))).2).val at h1
          simpa using h1)
      have hf : f₁ = f₂ := funext (fun r => (hfg r).1)
      have hg : g₁ = g₂ := funext (fun r => (hfg r).2)
      exact ⟨congrArg lift hf, congrArg lift hg⟩
  · rw [Finset.card_map, Fintype.card_piFinset]
    simp
  · rw [Finset.card_map, Fintype.card_piFinset]
    simp

/-- Vanishing-error sum capacity of the ternary adder MAC: `C_Sh^{(3)} = log₂(2 + 2√2)`. -/
noncomputable def Csh3 : ℝ := log2 (2 + 2 * Real.sqrt 2)

/-- Optimal odd-output probability `a* = √2 - 1`. -/
noncomputable def aStar : ℝ := Real.sqrt 2 - 1

/-- Auxiliary function `F(r) = h₂(r) + 3/2 - r/2` from Theorem 1. -/
noncomputable def F_func (r : ℝ) : ℝ := binaryEntropy r + 3 / 2 - r / 2

/-- The objective `Φ_λ(x, y)` in Theorem 1(a). -/
noncomputable def Phi (δ lam x y : ℝ) : ℝ :=
  let r := x + y - 2 * x * y
  F_func r - x * y / 2 + lam * (binaryEntropy x - x * y - δ * (1 - x) * (1 - y))

/-- Parametric unbalanced binary corner bound hypothesis from Theorem 2(b)
    (instantiated with `β₀ = 0.4228` by Austrin–Kaski–Koivisto–Nederlof 2018, Theorem 1). -/
def HasBinaryCornerBound (β₀ : ℝ) : Prop :=
  0 ≤ β₀ ∧ β₀ ≤ 1 ∧
  ∀ τ : ℝ, 0 < τ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m → ∀ U V : Finset (Fin m → Fin 2), IsUD 2 m U V →
      (2 : ℝ) ^ ((1 - ε₀) * (m : ℝ)) ≤ (U.card : ℝ) →
      (V.card : ℝ) ≤ (2 : ℝ) ^ ((β₀ + τ) * (m : ℝ))

end InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac

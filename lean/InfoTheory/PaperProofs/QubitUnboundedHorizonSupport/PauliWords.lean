import InfoTheory.PaperProofs.QubitUniformHorizonSharpSupport.RepetitionBounds
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Cube

/-!
# Kraus words of the biased Pauli channel

For the channel `Z_p ∘ X_q` the `k`-fold Kraus operator with phase word `α` and flip word `β`
maps `|v⟩` to `√(p_α q_β) (-1)^{α·(v⊕β)} |v⊕β⟩`. This gives closed forms of the output
`Z_p^{⊗k}(X_q^{⊗k}(ρ))` and of the complementary output on binary-word indices.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitRepetition QubitUniformHorizonSharp
open Known.Certificates.QuantumCapacitySingleLetter (channelPowerCompApply_eq gramMat)

variable {k : ℕ}

/-- `(-1)^{a u}` for bits. -/
def bitSgn (a u : Bool) : ℝ := if a && u then -1 else 1

/-- `(-1)^{α·u}` for words. -/
noncomputable def wordSgn (α u : Word k) : ℝ := ∏ i, bitSgn (α i) (u i)

/-- Bitwise sum of two words. -/
def xorW (x e : Word k) : Word k := fun i => xor (x i) (e i)

@[simp] theorem xorW_xorW (x e : Word k) : xorW (xorW x e) e = x := by
  funext i; simp [xorW]

theorem xorW_comm (x e : Word k) : xorW x e = xorW e x := by
  funext i; simp [xorW, Bool.xor_comm]

@[simp] theorem xorW_zero (x : Word k) : xorW x (fun _ => false) = x := by
  funext i; simp [xorW]

@[simp] theorem xorW_self (x : Word k) : xorW x x = fun _ => false := by
  funext i; simp [xorW]

theorem xorW_eq_iff {x v e : Word k} : x = xorW v e ↔ v = xorW x e := by
  constructor <;> rintro rfl <;> simp

/-- Translation by a fixed word is a permutation of the cube. -/
def xorEquiv (e : Word k) : Word k ≃ Word k where
  toFun x := xorW x e
  invFun x := xorW x e
  left_inv x := xorW_xorW x e
  right_inv x := xorW_xorW x e

theorem bitSgn_sq (a u : Bool) : bitSgn a u * bitSgn a u = 1 := by
  cases a <;> cases u <;> simp [bitSgn]

theorem wordSgn_sq (α u : Word k) : wordSgn α u * wordSgn α u = 1 := by
  rw [wordSgn, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => bitSgn_sq _ _

/-- The single-qubit character sum. -/
theorem sum_noiseBit_sgn (p : ℝ) (u v : Bool) :
    ∑ a, noiseBit p a * bitSgn a u * bitSgn a v = bitKern (1 - 2 * p) u v := by
  cases u <;> cases v <;> simp [Fintype.sum_bool, noiseBit, bitSgn, bitKern] <;> ring

/-- The dephasing kernel is a character sum: `Σ_α p_α (-1)^{α·x} (-1)^{α·y} = (1-2p)^{d(x,y)}`. -/
theorem sum_noiseWord_sgn (p : ℝ) (x y : Word k) :
    ∑ α, noiseWord p α * wordSgn α x * wordSgn α y = kern (1 - 2 * p) x y := by
  have h (α : Word k) : noiseWord p α * wordSgn α x * wordSgn α y =
      ∏ i, (noiseBit p (α i) * bitSgn (α i) (x i) * bitSgn (α i) (y i)) := by
    simp only [noiseWord, wordSgn, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [sum_word_prod (fun i a => noiseBit p a * bitSgn a (x i) * bitSgn a (y i)), kern_eq_prod]
  exact Finset.prod_congr rfl fun i _ => sum_noiseBit_sgn p (x i) (y i)

/-- Entry `⟨u| Z^a X^b |v⟩`. -/
def pauliEntry (a b u v : Bool) : ℝ := if u = xor v b then bitSgn a u else 0

private theorem inv_sqrt_two_sq :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The single-use Kraus operators of the biased Pauli channel are `√(p_a q_b) Z^a X^b`. -/
theorem biasedPauli_kraus_entry {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) (a b u v : Bool) :
    (biasedPauli p q hp₀ hp₁ hq₀ hq₁).kraus (krausBits (a, b))
        (finTwoEquiv.symm u) (finTwoEquiv.symm v) =
      ((Real.sqrt (noiseBit p a) * Real.sqrt (noiseBit q b) * pauliEntry a b u v : ℝ) : ℂ) := by
  change (hadamardQubit * flipKraus p q (krausBits.symm (krausBits (a, b))) * hadamardQubit)
    (finTwoEquiv.symm u) (finTwoEquiv.symm v) = _
  rw [Equiv.symm_apply_apply]
  have hs := inv_sqrt_two_sq
  set h : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hh
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardQubit, Matrix.smul_apply,
    smul_eq_mul]
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp [flipKraus, pauliEntry, bitSgn, finTwoEquiv, noiseBit, ← hh] <;>
    simp only [show ∀ X : ℂ, h * X * h = X * (h * h) from fun X => by ring, hs] <;> ring

/-- Product Kraus operator with phase word `α` and flip word `β`. -/
noncomputable def krausWord (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (α β : Word k) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  kronPowerMat k (fun i => (biasedPauli p q hp₀ hp₁ hq₀ hq₁).kraus (krausBits (α i, β i)))

theorem prod_pauliEntry (α β u v : Word k) :
    ∏ i, pauliEntry (α i) (β i) (u i) (v i) = if u = xorW v β then wordSgn α u else 0 := by
  split_ifs with h
  · subst h
    exact Finset.prod_congr rfl fun i _ => by simp [pauliEntry, xorW]
  · have hne : ¬ ∀ i, u i = xor (v i) (β i) := fun h' => h (funext h')
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => absurd h hi)

theorem krausWord_entry {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (α β u v : Word k) :
    krausWord p q hp₀ hp₁ hq₀ hq₁ α β (wordIndex k u) (wordIndex k v) =
      ((if u = xorW v β then rootWord p α * rootWord q β * wordSgn α u else 0 : ℝ) : ℂ) := by
  rw [krausWord, kronPower_entry]
  simp_rw [biasedPauli_kraus_entry]
  rw [← Complex.ofReal_prod]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_pauliEntry]
  split_ifs
  · rfl
  · simp

/-- Collapse a sum against a translation indicator. -/
theorem sum_ite_xor {M : Type*} [AddCommMonoid M] (x β : Word k) (f : Word k → M) :
    ∑ v, (if x = xorW v β then f v else 0) = f (xorW x β) := by
  rw [Finset.sum_eq_single (xorW x β)]
  · simp
  · intro v _ hv
    rw [if_neg]
    rintro rfl
    exact hv (by simp)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_ite_xor_mul (x β : Word k) (a : ℂ) (f : Word k → ℂ) :
    ∑ v, (if x = xorW v β then a else 0) * f v = a * f (xorW x β) := by
  simp_rw [ite_mul, zero_mul]
  exact sum_ite_xor x β (fun v => a * f v)

theorem sum_mul_ite_xor (x β : Word k) (a : ℂ) (f : Word k → ℂ) :
    ∑ v, f v * (if x = xorW v β then a else 0) = f (xorW x β) * a := by
  simp_rw [mul_ite, mul_zero]
  exact sum_ite_xor x β (fun v => f v * a)

theorem ofReal_ite' (c : Prop) [Decidable c] (a b : ℝ) :
    ((if c then a else b : ℝ) : ℂ) = if c then (a : ℂ) else (b : ℂ) := by
  split_ifs <;> rfl

theorem conj_ite' (c : Prop) [Decidable c] (a : ℂ) :
    (starRingEnd ℂ) (if c then a else 0) = if c then (starRingEnd ℂ) a else 0 := by
  split_ifs <;> simp

theorem sum_fin_eq_sum_word {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ k) → M) :
    ∑ i, f i = ∑ w : Word k, f (wordIndex k w) :=
  ((wordIndex k).sum_comp f).symm

/-- The output of `k` uses: dephasing multiplies the bit-flipped state by `(1-2p)^{d(x,y)}`. -/
theorem biasedPauli_power_apply {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) (ρ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (x y : Word k) :
    channelPowerApply (biasedPauli p q hp₀ hp₁ hq₀ hq₁) k ρ (wordIndex k x) (wordIndex k y) =
      (kern (1 - 2 * p) x y : ℂ) *
        ∑ β, (noiseWord q β : ℂ) * ρ (wordIndex k (xorW x β)) (wordIndex k (xorW y β)) := by
  unfold channelPowerApply
  rw [Matrix.sum_apply]
  change ∑ s : Fin k → Fin 4, _ = _
  rw [← (krausWords k).sum_comp, Fintype.sum_prod_type]
  have hterm (α β : Word k) :
      (kronPowerMat k (fun i => (biasedPauli p q hp₀ hp₁ hq₀ hq₁).kraus (krausWords k (α, β) i)) *
          ρ * (kronPowerMat k (fun i => (biasedPauli p q hp₀ hp₁ hq₀ hq₁).kraus
            (krausWords k (α, β) i)))ᴴ) (wordIndex k x) (wordIndex k y) =
        ((noiseWord p α * noiseWord q β * wordSgn α x * wordSgn α y : ℝ) : ℂ) *
          ρ (wordIndex k (xorW x β)) (wordIndex k (xorW y β)) := by
    change (krausWord p q hp₀ hp₁ hq₀ hq₁ α β * ρ * (krausWord p q hp₀ hp₁ hq₀ hq₁ α β)ᴴ)
      (wordIndex k x) (wordIndex k y) = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin_eq_sum_word, krausWord_entry,
      Complex.star_def, ofReal_ite', Complex.ofReal_zero, conj_ite', Complex.conj_ofReal,
      sum_ite_xor_mul, sum_mul_ite_xor]
    rw [← rootWord_mul_self hp₀ hp₁ α, ← rootWord_mul_self hq₀ hq₁ β]
    push_cast
    ring
  simp_rw [hterm]
  rw [← sum_noiseWord_sgn p x y]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

/-- The complementary output on product Kraus labels `(α, β)`. -/
theorem biasedPauli_power_compApply {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) (ρ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (α β α' β' : Word k) :
    channelPowerCompApply (biasedPauli p q hp₀ hp₁ hq₀ hq₁) k ρ
        (environmentIndex k (α, β)) (environmentIndex k (α', β')) =
      ∑ u, ((rootWord q β * rootWord q β' : ℝ) : ℂ) *
          ρ (wordIndex k (xorW u β)) (wordIndex k (xorW u β')) *
        ((rootWord p α * wordSgn α u * (rootWord p α' * wordSgn α' u) : ℝ) : ℂ) := by
  rw [channelPowerCompApply_eq]
  have hk (a : Word k × Word k) :
      (fun i => (biasedPauli p q hp₀ hp₁ hq₀ hq₁).kraus
        (finFunctionFinEquiv.symm (environmentIndex k a) i)) =
        (fun i => (biasedPauli p q hp₀ hp₁ hq₀ hq₁).kraus (krausBits (a.1 i, a.2 i))) := by
    funext i
    change hadamardQubit * flipKraus p q
        (krausBits.symm (finFunctionFinEquiv.symm (environmentIndex k a) i)) * hadamardQubit =
      hadamardQubit * flipKraus p q (krausBits.symm (krausBits (a.1 i, a.2 i))) * hadamardQubit
    simp only [environmentIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [show (krausWords k) a i = krausBits (a.1 i, a.2 i) from rfl, Equiv.symm_apply_apply]
  change (kronPowerMat k (fun i => (biasedPauli p q hp₀ hp₁ hq₀ hq₁).kraus
      (finFunctionFinEquiv.symm (environmentIndex k (α, β)) i)) * ρ *
        (kronPowerMat k (fun i => (biasedPauli p q hp₀ hp₁ hq₀ hq₁).kraus
          (finFunctionFinEquiv.symm (environmentIndex k (α', β')) i)))ᴴ).trace = _
  rw [hk (α, β), hk (α', β')]
  change (krausWord p q hp₀ hp₁ hq₀ hq₁ α β * ρ * (krausWord p q hp₀ hp₁ hq₀ hq₁ α' β')ᴴ).trace = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    sum_fin_eq_sum_word, krausWord_entry, Complex.star_def, ofReal_ite', Complex.ofReal_zero,
    conj_ite', Complex.conj_ofReal, sum_ite_xor_mul, sum_mul_ite_xor]
  refine Finset.sum_congr rfl fun u _ => ?_
  push_cast
  ring

end InfoTheory.PaperProofs.QubitUnboundedHorizon

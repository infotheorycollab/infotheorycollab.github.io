import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Defs
import Mathlib.Logic.Function.DependsOn

/-!
# Product Weights on Bit Vectors

Expectation of functions of disjoint sets of independent bits factorizes.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Product weight of a bit vector. -/
def pwt {ι : Type*} [Fintype ι] (w : ι → Bool → ℝ) (e : ι → Bool) : ℝ := ∏ i, w i (e i)

lemma sum_pwt {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → Bool → ℝ}
    (hw : ∀ i, w i true + w i false = 1) : ∑ e, pwt w e = 1 := by
  unfold pwt
  rw [← Fintype.prod_sum (fun i b => w i b)]
  exact Finset.prod_eq_one fun i _ => by rw [Fintype.sum_bool]; exact hw i

lemma pwt_nonneg {ι : Type*} [Fintype ι] {w : ι → Bool → ℝ} (hw : ∀ i b, 0 ≤ w i b) (e : ι → Bool) :
    0 ≤ pwt w e := Finset.prod_nonneg fun i _ => hw i _

/-- Take the coordinates in `S` from `a` and the others from `b`. -/
def mixBits {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι → Bool) : ι → Bool :=
  fun i => if i ∈ S then a i else b i

lemma mixBits_invol {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι → Bool) :
    mixBits S (mixBits S a b) (mixBits S b a) = a := by
  funext i; unfold mixBits; split_ifs <;> rfl

/-- Functions of disjoint coordinate sets are independent. -/
lemma sum_pwt_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → Bool → ℝ}
    (hw : ∀ i, w i true + w i false = 1) (S : Finset ι) {f g : (ι → Bool) → ℝ}
    (hf : ∀ a b, (∀ i ∈ S, a i = b i) → f a = f b) (hg : ∀ a b, (∀ i, i ∉ S → a i = b i) → g a = g b) :
    ∑ e, pwt w e * (f e * g e) = (∑ e, pwt w e * f e) * ∑ e, pwt w e * g e := by
  let Φ : (ι → Bool) × (ι → Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun p => (mixBits S p.1 p.2, mixBits S p.2 p.1)
      invFun := fun p => (mixBits S p.1 p.2, mixBits S p.2 p.1)
      left_inv := fun p => Prod.ext (mixBits_invol S _ _) (mixBits_invol S _ _)
      right_inv := fun p => Prod.ext (mixBits_invol S _ _) (mixBits_invol S _ _) }
  have hW : ∀ a b, pwt w (mixBits S a b) * pwt w (mixBits S b a) = pwt w a * pwt w b := by
    intro a b
    unfold pwt
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    unfold mixBits; split_ifs
    · rfl
    · exact mul_comm _ _
  have h1 : (∑ e, pwt w e * f e) * ∑ e, pwt w e * g e =
      ∑ p : (ι → Bool) × (ι → Bool), pwt w p.1 * pwt w p.2 * (f p.1 * g p.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; ring
  have h2 : ∑ p : (ι → Bool) × (ι → Bool), pwt w p.1 * pwt w p.2 * (f p.1 * g p.1) =
      ∑ e, pwt w e * (f e * g e) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    have : ∀ b, pwt w a * pwt w b * (f a * g a) = pwt w a * (f a * g a) * pwt w b := fun b => by ring
    simp only [this]
    rw [← Finset.mul_sum, sum_pwt hw, mul_one]
  rw [h1, ← h2, ← Φ.sum_comp]
  apply Finset.sum_congr rfl; rintro ⟨a, b⟩ _
  change pwt w (mixBits S a b) * pwt w (mixBits S b a) * (f (mixBits S a b) * g (mixBits S a b)) = _
  rw [hW, hf (mixBits S a b) a (fun i hi => by simp [mixBits, hi]),
    hg (mixBits S a b) b (fun i hi => by simp [mixBits, hi])]

/-- Products of functions of pairwise disjoint coordinate sets. -/
lemma sum_pwt_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {w : ι → Bool → ℝ}
    (hw : ∀ i, w i true + w i false = 1) (K : Finset κ) (T : κ → Finset ι) (f : κ → (ι → Bool) → ℝ)
    (hf : ∀ k ∈ K, ∀ a b, (∀ i ∈ T k, a i = b i) → f k a = f k b)
    (hT : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (T k) (T l)) :
    ∑ e, pwt w e * ∏ k ∈ K, f k e = ∏ k ∈ K, ∑ e, pwt w e * f k e := by
  induction K using Finset.induction with
  | empty => simp [sum_pwt hw]
  | insert a K ha ih =>
    simp only [Finset.prod_insert ha]
    rw [sum_pwt_mul hw (T a) (f := f a) (g := fun e => ∏ k ∈ K, f k e)
      (hf a (Finset.mem_insert_self _ _)) ?_, ih ?_ ?_]
    · intro k hk; exact hf k (Finset.mem_insert_of_mem hk)
    · intro k hk l hl; exact hT k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl)
    · intro a' b' h
      apply Finset.prod_congr rfl; intro k hk
      apply hf k (Finset.mem_insert_of_mem hk)
      intro i hi
      apply h
      intro hia
      have hne : a ≠ k := fun h' => ha (h' ▸ hk)
      exact Finset.disjoint_left.mp (hT a (Finset.mem_insert_self _ _) k (Finset.mem_insert_of_mem hk) hne)
        hia hi

/-- Law of independent bits read through disjoint coordinate sets. -/
lemma sum_pwt_joint {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {w : ι → Bool → ℝ} (hw : ∀ i, w i true + w i false = 1) (T : κ → Finset ι)
    (Y : κ → (ι → Bool) → Bool) (hY : ∀ k a b, (∀ i ∈ T k, a i = b i) → Y k a = Y k b)
    (hT : ∀ k l, k ≠ l → Disjoint (T k) (T l)) (F : (κ → Bool) → ℝ) :
    ∑ e, pwt w e * F (fun k => Y k e) =
      ∑ b : κ → Bool, (∏ k, ∑ e, pwt w e * if Y k e = b k then 1 else 0) * F b := by
  have h : ∀ b : κ → Bool, (∏ k, ∑ e, pwt w e * if Y k e = b k then 1 else 0) =
      ∑ e, pwt w e * if (fun k => Y k e) = b then 1 else 0 := by
    intro b
    rw [← sum_pwt_prod hw Finset.univ T (fun k e => if Y k e = b k then (1 : ℝ) else 0)
      (fun k _ a c hac => by simp only [hY k a c hac]) (fun k _ l _ hkl => hT k l hkl)]
    apply Finset.sum_congr rfl; intro e _
    congr 1
    by_cases hb : (fun k => Y k e) = b
    · rw [if_pos hb]
      exact Finset.prod_eq_one fun k _ => if_pos (congrFun hb k)
    · rw [if_neg hb]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_eq_single (fun k => Y k e)]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-! ## Gate noise -/

/-- Weights of independent `Bern(δ)` flips. -/
def nwt (δ : ℝ) {G : ℕ} : Fin G → Bool → ℝ := fun _ b => if b then δ else 1 - δ

lemma nwt_sum (δ : ℝ) {G : ℕ} (g : Fin G) : nwt δ g true + nwt δ g false = 1 := by simp [nwt]

lemma circuitOutputProb_eq {n K G : ℕ} (C : BoolCircuit n K G) (δ : ℝ) (x : Fin n → Bool) :
    circuitOutputProb C δ x =
      ∑ e, pwt (nwt δ) e * if evalWire C x e C.outWire.1 C.outWire.2 then 1 else 0 := by
  unfold circuitOutputProb pwt nwt
  apply Finset.sum_congr rfl; intro e _; rw [mul_comm]

lemma circuitOutputProb_mem {n K G : ℕ} (C : BoolCircuit n K G) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (x : Fin n → Bool) : 0 ≤ circuitOutputProb C δ x ∧ circuitOutputProb C δ x ≤ 1 := by
  have hn : ∀ e : Fin G → Bool, 0 ≤ pwt (nwt δ) e :=
    pwt_nonneg fun i b => by unfold nwt; split_ifs <;> linarith
  rw [circuitOutputProb_eq]
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (hn e) (by split_ifs <;> norm_num)
  · exact (Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (hn e)
      (by split_ifs <;> norm_num)).trans_eq (sum_pwt (nwt_sum δ (G := G)))

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

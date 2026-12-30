import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerMoments

/-! Moment of a score that ignores tests meeting a known positive set. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

noncomputable section

variable {n T B D : ℕ}
variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

theorem clear_iff (S : Finset (Fin n)) (i : Fin n) (j : Fin D) (a : Fin n → Fin B) :
    clearBit G S i j a = true ↔ ∀ k ∈ S, k ≠ i → G i k j → a k ≠ a i := by
  simp only [clearBit, decide_eq_true_eq, donors, mem_filter]
  grind

theorem hit_iff (hg : Groups row G) (S : Finset (Fin n)) (i : Fin n)
    (j : Fin D) (a : Fin n → Fin B) :
    hit G S i j a = true ↔ i ∈ S ∨ ¬clearBit G S i j a = true := by
  have hii : G i i j := ((hg i i j j (a i) (a i)).mp rfl).2.2
  rw [clear_iff,hit,decide_eq_true_eq]
  grind

def maskWeight (G : Fin n → Fin n → Fin D → Prop) (P : Finset (Fin n))
    (i : Fin n) (w : Fin D → Bool → ℝ) (j : Fin D) (a : Fin n → Fin B) (y : Bool) : ℝ :=
  if clearBit G P i j a then w j y else 0

def response (p : ℝ) (w : Bool → ℝ) :=
  p*Real.exp (w false)+(1-p)*Real.exp (w true)

def clearProb (B : ℕ) (G : Fin n → Fin n → Fin D → Prop) (S : Finset (Fin n))
    (i : Fin n) (j : Fin D) := (1-1/(B:ℝ))^(donors G S i j).card

private theorem selective_row (hg : Groups row G) (p : ℝ) {S P : Finset (Fin n)}
    (hP : P ⊆ S) (i : Fin n) (w : Fin D → Bool → ℝ) (j : Fin D) (a : Fin n → Fin B) :
    (∑ y, bitMass p (hit G S i j a) y * Real.exp (maskWeight G P i w j a y)) =
      1 + (if clearBit G P i j a then (1:ℝ) else 0) * (response p (w j)-1) +
      (if clearBit G S i j a then (1:ℝ) else 0) *
        (if i ∈ S then 0 else response (1-p) (w j)-response p (w j)) := by
  have hm : clearBit G S i j a = true → clearBit G P i j a = true :=
    (clear_iff P i j a).mpr ∘ (fun h k hk => h k (hP hk)) ∘ (clear_iff S i j a).mp
  have hh := hit_iff hg S i j a
  cases hp : clearBit G P i j a <;> cases hs : clearBit G S i j a <;>
    cases hy : hit G S i j a <;> by_cases hi : i ∈ S <;>
    simp [Fintype.sum_bool,bitMass,maskWeight,response,hp,hs,hy,hi] at hm hh ⊢ <;> ring

variable [Nonempty (Fin B)]

theorem count_clear (B : ℕ) [Nonempty (Fin B)] (G : Fin n → Fin n → Fin D → Prop)
    (S : Finset (Fin n)) (i : Fin n) (j : Fin D) :
    (∑ a : Fin n → Fin B, if clearBit G S i j a then (1:ℝ) else 0) =
      (Fintype.card (Fin n → Fin B):ℝ)*clearProb B G S i j := by
  have hi : i ∉ donors G S i j := by simp [donors]
  refine Eq.trans ?_ (clear_chance (B := B) _ _ hi)
  unfold weight
  apply sum_congr rfl
  intro a _
  simp only [clearBit, decide_eq_true_eq]
  <;> split_ifs <;> rfl

theorem selective_moment (hg : Groups row G) (p : ℝ) {S P : Finset (Fin n)}
    (hP : P ⊆ S) (i : Fin n) (w : Fin D → Bool → ℝ) (j : Fin D) :
    layerMoment p G S i (maskWeight (B := B) G P i w) j =
      (Fintype.card (Fin n → Fin B):ℝ) *
      (1 + clearProb B G P i j * (response p (w j)-1) +
        clearProb B G S i j * (if i ∈ S then 0 else response (1-p) (w j)-response p (w j))) := by
  unfold layerMoment
  simp_rw [selective_row hg p hP i w j]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    count_clear, count_clear, sum_const, card_univ, nsmul_eq_mul]
  ring

end

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``selective_moment
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"

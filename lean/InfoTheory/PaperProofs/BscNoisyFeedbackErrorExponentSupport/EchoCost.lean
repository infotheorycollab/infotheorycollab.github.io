import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BinaryPair

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section

variable {m n : ℕ}

def echoStep (g : Bool → Bool → ℝ) (enc : FeedbackEncoder m n) (i : Fin m) : Step Bool n :=
  fun t x => g (enc t i x)

def bitSign (x : Bool) : ℝ := if x then 1 else -1

def inputSign (enc : FeedbackEncoder m n) (i : Fin m) (t : Fin n) (x : Fin n → Bool) :=
  bitSign (enc t i (history x t))

def echoMean (g : Bool → Bool → ℝ) (enc : FeedbackEncoder m n) (i : Fin m) (t : Fin n) :=
  ∑ x, path (echoStep g enc i) x * inputSign enc i t x

theorem echoMean_bounds (g : Bool → Bool → ℝ) (h₀ : ∀ a b, 0 ≤ g a b)
    (hg : ∀ a, ∑ b, g a b = 1) (enc : FeedbackEncoder m n) (i : Fin m) (t : Fin n) :
    -1 ≤ echoMean g enc i t ∧ echoMean g enc i t ≤ 1 := by
  have h := path_mass (echoStep g enc i) (fun _ _ => hg _)
  have hw (x : Fin n → Bool) : 0 ≤ path (echoStep g enc i) x :=
    Finset.prod_nonneg fun _ _ => h₀ _ _
  unfold echoMean
  constructor
  · rw [← h, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro x _
    unfold inputSign bitSign
    split <;> linarith [hw x]
  · rw [← h]
    apply Finset.sum_le_sum
    intro x _
    unfold inputSign bitSign
    split <;> linarith [hw x]

theorem echo_factor (Q : Bool → Bool → Triple → ℝ) (g : Bool → Bool → ℝ)
    (h : ∀ a b e, marginal Prod.snd (Q a b) e = g a e.1 * g b e.2)
    (enc : FeedbackEncoder m n) (i j : Fin m) (t : Fin n) :
    (∑ y, path (pairStep Q enc i j) y *
      (inputSign enc i t (fun s => (y s).2.1) * inputSign enc j t (fun s => (y s).2.2))) =
      echoMean g enc i t * echoMean g enc j t := by
  let l := echoStep g enc i
  let r := echoStep g enc j
  let k : Step Obs n := fun t x b => l t (Prod.fst ∘ x) b.1 * r t (Prod.snd ∘ x) b.2
  have hh : ∀ t x (f : Obs → ℝ), (∑ a, pairStep Q enc i j t x a * f a.2) =
      ∑ b, k t (Prod.snd ∘ x) b * f b := by
    intro t x f
    rw [marginal_test Prod.snd]
    simp only [pairStep, h]
    rfl
  exact (path_project Prod.snd _ k hh
    (fun z => inputSign enc i t (Prod.fst ∘ z) * inputSign enc j t (Prod.snd ∘ z))).trans
      (path_product k l r (fun _ _ _ _ => rfl) (inputSign enc i t) (inputSign enc j t))

theorem echo_cost (Q : Bool → Bool → Triple → ℝ) (g : Bool → Bool → ℝ)
    (hk : ∀ a b, ∑ x, Q a b x = 1)
    (h : ∀ a b e, marginal Prod.snd (Q a b) e = g a e.1 * g b e.2)
    (enc : FeedbackEncoder m n) (i j : Fin m) (c d : ℝ) :
    (∑ y, path (pairStep Q enc i j) y * total (pairCost c d enc i j) y) =
      ∑ t, (c + (d-c) * ((1-echoMean g enc i t * echoMean g enc j t)/2)) := by
  let w := path (pairStep Q enc i j)
  have hw : ∑ y, w y = 1 := path_mass _ (fun _ _ => hk _ _)
  have he (t : Fin n) (y : Fin n → Triple) :
      w y * pairCost c d enc i j t (history y t) (y t) =
      w y * ((c+d)/2) - w y * (inputSign enc i t (fun s => (y s).2.1) *
        inputSign enc j t (fun s => (y s).2.2)) * ((d-c)/2) := by
    have aux (a b : Bool) :
        w y * (if a = b then c else d) =
        w y * ((c+d)/2) - w y * (bitSign a * bitSign b) * ((d-c)/2) := by
      cases a <;> cases b <;> simp [bitSign] <;> ring
    exact aux (enc t i (fun s => (history y t s).2.1)) (enc t j (fun s => (history y t s).2.2))
  change (∑ y, w y * total _ y) = _
  simp only [total, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw]
  unfold w
  rw [echo_factor Q g h]
  ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``echoMean_bounds, ``echo_factor, ``echo_cost] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

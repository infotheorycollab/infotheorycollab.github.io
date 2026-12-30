import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectCover

/-! A packing bound for codes with side information and uniformly distributed true output. -/
open InfoTheory.Bridge Finset
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {A X Y M S : Type} [Fintype A] [Fintype X] [Fintype Y] [Fintype M]

def draws (π : ProbDist X) (M : Type) [Fintype M] : ProbDist (M → X) where
  pmf c := ∏ m, π.pmf (c m)
  nonneg _ := prod_nonneg fun _ _ => π.nonneg _
  sum_one := by rw [← Fintype.prod_sum]; simp [π.sum_one]

-- Adapted from the private pair-factorization lemma in Bridge.BroadcastCoding.
private lemma pair_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ProbDist X) (i₀ i₁ : ι) (hne : i₁ ≠ i₀) (f h : X → ℝ) :
    ∑ g : ι → X, (∏ i : ι, Q.pmf (g i)) * (f (g i₀) * h (g i₁)) =
      (∑ x : X, Q.pmf x * f x) * (∑ x' : X, Q.pmf x' * h x') := by
  let F : ι → X → ℝ := fun i x =>
    if i = i₀ then Q.pmf x * f x else if i = i₁ then Q.pmf x * h x else Q.pmf x
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
  have hfun : ∀ g : ι → X,
      (∏ i : ι, Q.pmf (g i)) * (f (g i₀) * h (g i₁)) = ∏ i : ι, F i (g i) := by
    intro g
    rw [← Finset.mul_prod_erase Finset.univ (fun i => Q.pmf (g i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i => Q.pmf (g i)) hi₁_mem,
        ← Finset.mul_prod_erase Finset.univ (fun i => F i (g i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i => F i (g i)) hi₁_mem]
    have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁, F i (g i) =
        ∏ i ∈ (Finset.univ.erase i₀).erase i₁, Q.pmf (g i) :=
      Finset.prod_congr rfl fun i hi => by
        have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have h2 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [F, h1, h2]
    rw [hrest]; simp only [F, hne, ↓reduceIte]; ring
  simp_rw [hfun, ← Fintype.prod_sum F]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ x : X, F i x) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i => ∑ x : X, F i x) hi₁_mem]
  have hi₀_sum : ∑ x : X, F i₀ x = ∑ x : X, Q.pmf x * f x := by simp [F]
  have hi₁_sum : ∑ x : X, F i₁ x = ∑ x : X, Q.pmf x * h x := by simp [F, hne]
  have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁, ∑ x : X, F i x = 1 :=
    Finset.prod_eq_one fun i hi => by
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have h2 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp only [F, h1, h2, ↓reduceIte]; exact Q.sum_one
  rw [hi₀_sum, hi₁_sum, hrest, mul_one]

lemma avg_pair (π : ProbDist X) {i j : M} (hne : j ≠ i) (F : X → X → ℝ) :
    avg (draws π M) (fun c => F (c i) (c j)) = avg π (fun y => avg π (fun x => F x y)) := by
  have hf (c : M → X) : F (c i) (c j) = ∑ y, F (c i) y * flag (c j = y) := by simp [flag]
  simp_rw [hf]
  rw [avg_sum]
  unfold avg
  apply sum_congr rfl
  intro y _
  rw [show (draws π M).pmf = fun c => ∏ m, π.pmf (c m) from rfl,
      pair_factor π i j hne (fun x => F x y) (fun x => flag (x = y))]
  simp [flag, mul_comm]

lemma union_le {I : Type} [Fintype I] {P : Prop} {G : I → Prop}
    (h : P → ∃ i, G i) : flag P ≤ ∑ i, flag (G i) := by
  by_cases hp : P
  · obtain ⟨i,hi⟩ := h hp
    exact le_trans (by simp [flag, hp, hi] : flag P ≤ flag (G i))
      (single_le_sum (f := fun j => flag (G j)) (fun j _ => flag_nn _) (mem_univ _))
  · simpa [flag, hp] using (sum_nonneg (s := univ) (fun i _ => flag_nn (G i)))

def pick [Nonempty M] (G : M → Prop) : M :=
  if h : ∃ m, G m then h.choose else Classical.arbitrary _

lemma pick_le [Nonempty M] (G : M → Prop) (m : M) :
    flag (pick G ≠ m) ≤ flag (¬G m) + ∑ j, flag (j ≠ m ∧ G j) := by
  by_cases hg : G m
  · have hp : G (pick G) := by
      unfold pick
      rw [dite_eq_left (show ∃ m, G m from ⟨m,hg⟩)]
      exact Classical.choose_spec _
    exact le_add_of_nonneg_of_le (flag_nn _) (union_le fun h => ⟨_,h,hp⟩)
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => flag_nn _)
    unfold flag
    split <;> simp

/-- The state may include the message itself and any past noise. The test for the true
message must pass on good states, and each competing input must have a small acceptance
set under the uniformizing law. No independence between side information and message. -/
theorem pack [Nonempty M] (P : ProbDist A) (π : ProbDist X) (m : A → M)
    (s : A → S) (out : A → X → Y) (test : S → X → Y → Prop)
    (good : A → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hit : ∀ a, good a → ∀ x, test (s a) x (out a x))
    (falseAlarm : ∀ a, 0 < P.pmf a → ∀ x',
      avg π (fun x => flag (test (s a) x' (out a x))) ≤ δ) :
    ∃ (e : M → X) (d : S → Y → M),
      avg P (fun a => flag (d (s a) (out a (e (m a))) ≠ m a)) ≤
        avg P (fun a => flag (¬good a)) + Fintype.card M * δ := by
  let d (e : M → X) (u : S) (y : Y) := pick (fun j => test u (e j) y)
  let C := draws π M
  obtain ⟨e,he⟩ := avg_min C (fun e =>
    avg P (fun a => flag (d e (s a) (out a (e (m a))) ≠ m a)))
  refine ⟨e,d e,he.trans ?_⟩
  rw [avg_comm, ← avg_const P ((Fintype.card M : ℝ) * δ), ← avg_add]
  apply sum_le_sum
  intro a _
  rcases (P.nonneg a).eq_or_lt with ha|ha
  · simp [← ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  let G (c : M → X) (j : M) := test (s a) (c j) (out a (c (m a)))
  have hu (c : M → X) : flag (pick (G c) ≠ m a) ≤
      flag (¬good a) + ∑ j, flag (j ≠ m a ∧ G c j) := by
    apply (pick_le _ _).trans
    apply add_le_add _ le_rfl
    by_cases hg : good a
    · simp [flag, hg, G, hit a hg]
    · unfold flag
      split <;> simp
  refine (avg_le C hu).trans ?_
  rw [avg_add, avg_const, avg_sum]
  apply add_le_add le_rfl
  have heq : (Fintype.card M : ℝ) * δ = ∑ _ : M, δ := by simp
  rw [heq]
  apply sum_le_sum
  intro j _
  by_cases hj : j = m a
  · simpa [hj, flag] using hδ
  simp only [ne_eq, hj, not_false_eq_true, true_and, G, C]
  rw [avg_pair π hj (fun x y => flag (test (s a) y (out a x)))]
  exact (avg_le π (falseAlarm a ha)).trans (avg_const _ _).le


variable {Z : Type} [Fintype Z]

lemma score_avg (φ : X → Z ≃ Y) (π : ProbDist X) (z : Z)
    (h : ∀ y, (∑ x, if φ x z = y then π.pmf x else 0) = 1 / (Fintype.card Y : ℝ))
    (w : ProbDist Z) (x' : X) :
    avg π (fun x => w.pmf ((φ x').symm (φ x z))) = 1 / (Fintype.card Y : ℝ) := by
  calc
    _ = ∑ x, ∑ y, (if φ x z = y then π.pmf x else 0) * w.pmf ((φ x').symm y) := by
      simp [avg, ite_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, h]
      rw [← mul_sum, Equiv.sum_comp (φ x').symm w.pmf, w.sum_one, mul_one]

lemma score_block {n : ℕ} (φ : X → Z ≃ Y) (π : ProbDist X) (z : Fin n → Z)
    (h : ∀ t y, (∑ x, if φ x (z t) = y then π.pmf x else 0) = 1 / (Fintype.card Y : ℝ))
    (w : Fin n → ProbDist Z) (x' : Fin n → X) :
    avg (iidDist π n) (fun x => ∏ t, (w t).pmf ((φ (x' t)).symm (φ (x t) (z t)))) =
      (1 / (Fintype.card Y : ℝ)) ^ n := by
  simp only [avg, iidDist, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t x => π.pmf x * (w t).pmf ((φ (x' t)).symm (φ x (z t))))]
  have hh (t : Fin n) := score_avg φ π (z t) (h t) (w t) (x' t)
  unfold avg at hh
  simp [hh]

end
end InfoTheory.PaperProofs.Dmbc.Direct

import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenEvolution
import InfoTheory.Bridge.ContinuityAndShearer

/-! Finite Doeblin contraction for a stationary hidden kernel.
The minorization uses expectation order on all nonnegative functions. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable {X : Type} [Fintype X] {H : HiddenBinary X} {T : ℕ} {ε : ℝ}

structure Minorizes (H : HiddenBinary X) (T : ℕ) (ε : ℝ) where
  ν : ProbDist X
  lower : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → ∀ z, ε*av ν f ≤ H.act T f z

lemma expectation_interval (P : ProbDist X) {f : X → ℝ} {a b : ℝ}
    (h : ∀ x, a ≤ f x ∧ f x ≤ b) : a ≤ av P f ∧ av P f ≤ b := by
  constructor
  · rw [← av_const P a]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x).1 (P.nonneg _)
  rw [← av_const P b]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x).2 (P.nonneg _)

lemma Minorizes.reduce (h : Minorizes H T ε) (f : X → ℝ) {a d : ℝ}
    (hf : ∀ x, a ≤ f x ∧ f x ≤ a+d) :
    ∃ c, ∀ z, c ≤ H.act T f z ∧ H.act T f z ≤ c+(1-ε)*d := by
  refine ⟨a+ε*(av h.ν f-a),fun z => ?_⟩
  have hl := h.lower (fun x => f x-a) (fun x => sub_nonneg.mpr (hf x).1) z
  have hu := h.lower (fun x => a+d-f x) (fun x => sub_nonneg.mpr (hf x).2) z
  simp only [HiddenBinary.act,av_sub,av_const] at hl hu ⊢
  constructor <;> linarith

lemma Minorizes.span (h : Minorizes H T ε) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n r : ℕ) :
    ∃ a, ∀ z, a ≤ H.act (T*n+r) f z ∧ H.act (T*n+r) f z ≤ a+(1-ε)^n := by
  induction n with
  | zero =>
    simp only [mul_zero,zero_add,pow_zero]
    exact ⟨0,fun z => by rw [zero_add]; exact expectation_interval (H.evolve r z) hf⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h.reduce _ ha
    refine ⟨b,fun z => ?_⟩
    rw [Nat.mul_succ,show T*n+T+r = T+(T*n+r) by omega,H.act_add,
      pow_succ']
    exact hb z

lemma tv_event (P Q : ProbDist X) :
    ∃ f : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ tvDistance P Q = av P f-av Q f := by
  let f := fun x => if P.pmf x ≤ Q.pmf x then (0:ℝ) else 1
  refine ⟨f,fun x => by unfold f; split <;> norm_num,?_⟩
  rw [tvDistance_eq_sum_pos,av,av,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : P.pmf x ≤ Q.pmf x
  · simp [f,h,max_eq_right (sub_nonpos.mpr h)]
  simp [f,h,max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]

theorem Minorizes.mixing (h : Minorizes H T ε) (z : X) (j : ℕ) :
    tvDistance (H.evolve j z) H.stat ≤ (1-ε)^(j/T) := by
  obtain ⟨f,hf,he⟩ := tv_event (H.evolve j z) H.stat
  obtain ⟨a,ha⟩ := h.span f hf (j/T) (j%T)
  rw [Nat.div_add_mod] at ha
  have hs := (expectation_interval H.stat ha).1
  rw [H.act_stat] at hs
  rw [he]
  change H.act j f z-av H.stat f ≤ _
  linarith only [(ha z).2,hs]

end
run_cmd do
  for result in #[``expectation_interval, ``Minorizes.reduce, ``Minorizes.span, ``tv_event,
      ``Minorizes.mixing] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity

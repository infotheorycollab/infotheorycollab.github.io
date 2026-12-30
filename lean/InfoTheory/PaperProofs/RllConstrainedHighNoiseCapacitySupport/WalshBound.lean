import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshFlip

/-! Parseval and the (2,4) Bonami bound for arbitrary real coefficients
on the finite cube, by iterated conditioning on a single coordinate. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

lemma av_mixed {A : Type} [Fintype A] (P : ProbDist A) (f g r : A → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hr : ∀ x, r x ^ 2 = f x * g x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : av P f ≤ a^2) (h2 : av P g ≤ b^2) :
    av P r ≤ a*b := by
  have h : (av P r)^2 ≤ av P f * av P g := by
    unfold av
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun x _ => mul_nonneg (P.nonneg x) (hf x)
    · exact fun x _ => mul_nonneg (P.nonneg x) (hg x)
    intro x _
    rw [mul_pow,hr]
    ring
  have h0 : 0 ≤ av P g := sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hg x)
  have hu := h.trans (mul_le_mul h1 h2 h0 (sq_nonneg a))
  rw [← mul_pow] at hu
  exact le_of_sq_le_sq hu (mul_nonneg ha hb)

lemma walshWeight_nonneg (s : Finset (Fin T)) (w : Finset (Fin T) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) : 0 ≤ walshWeight s w c :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hc _) (sq_nonneg _)

theorem walsh_parseval (s : Finset (Fin T)) (w : Finset (Fin T) → ℝ) :
    av (iidDist fairSeed T) (fun x => walshSeries s w x ^ 2) = walshWeight s w 1 := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp [walshSeries,cellCharacter,walshWeight,av_const]
  | @insert i s hi ih => rw [walsh_second_step hi,walshWeight_insert hi,ih,ih,one_mul]

theorem walsh_bonami (s : Finset (Fin T)) (w : Finset (Fin T) → ℝ) :
    av (iidDist fairSeed T) (fun x => walshSeries s w x ^ 4) ≤ (walshWeight s w 3)^2 := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp [walshSeries,cellCharacter,walshWeight,av_const,← pow_mul]
  | @insert i s hi ih =>
    rw [walsh_fourth_step hi,walshWeight_insert hi]
    have h1 := ih w
    have h2 := ih (w ∘ insert i)
    have hm := av_mixed (iidDist fairSeed T)
      (fun x => walshSeries s w x ^ 4)
      (fun x => walshSeries s (w ∘ insert i) x ^ 4)
      (fun x => walshSeries s w x ^ 2 * walshSeries s (w ∘ insert i) x ^ 2)
      (fun _ => by positivity) (fun _ => by positivity) (fun _ => by ring)
      (walshWeight_nonneg s w (by norm_num : (0:ℝ) ≤ 3))
      (walshWeight_nonneg s (w ∘ insert i) (by norm_num : (0:ℝ) ≤ 3)) h1 h2
    nlinarith only [h1,h2,hm,sq_nonneg (walshWeight s (w ∘ insert i) 3)]

theorem walsh_third (s : Finset (Fin T)) (w : Finset (Fin T) → ℝ) :
    av (iidDist fairSeed T) (fun x => |walshSeries s w x| ^ 3) ≤
      Real.sqrt (walshWeight s w 1) * walshWeight s w 3 := by
  refine av_mixed (iidDist fairSeed T)
    (fun x => walshSeries s w x ^ 2) (fun x => walshSeries s w x ^ 4) _
    (fun _ => sq_nonneg _) (fun _ => by positivity) ?_ (Real.sqrt_nonneg _)
    (walshWeight_nonneg _ _ (by norm_num)) ?_ (walsh_bonami s w)
  · intro x
    rw [← pow_mul,mul_comm (3:ℕ),pow_mul,sq_abs]
    ring
  rw [walsh_parseval,Real.sq_sqrt (walshWeight_nonneg _ _ (by norm_num))]

end
run_cmd do
  for result in #[``av_mixed, ``walshWeight_nonneg, ``walsh_parseval,
      ``walsh_bonami, ``walsh_third] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity

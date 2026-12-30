import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.ExchangeRisk

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

theorem mean_delivered {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    maskExpect (n := N) ε hε hε' (fun e => deliveredCount e) = N * (1 - ε) := by
  induction N with
  | zero => simp [maskExpect, deliveredCount, Bridge.iidDist]
  | succ n ih =>
    have hand (e : Fin n → Bool) (b : Bool) :
        (deliveredCount (Fin.snoc e b) : ℝ) = deliveredCount e + if b then 0 else 1 := by
      simp only [deliveredCount, ← card_indicator, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      cases b <;> simp
    rw [maskExpect_snoc]
    have he (e : Fin n → Bool) : ε * deliveredCount (Fin.snoc e true) +
        (1 - ε) * deliveredCount (Fin.snoc e false) = (deliveredCount e : ℝ) + (1 - ε) := by
      simp only [hand, Bool.false_eq_true, ↓reduceIte, add_zero]
      ring
    simp only [he, maskExpect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      ProbDist.sum_one, one_mul] at ih ⊢
    rw [ih, Nat.cast_succ]
    ring

private noncomputable def worldLaw {X Y : Type*} {T N : ℕ} (s : PrivateSimulation X Y T N)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ProbDist ((Fin N → Bool) × Fin s.aliceTapes × Fin s.bobTapes) :=
  (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).prod (s.aliceLaw.prod s.bobLaw)

private theorem fixed_error_mean {X Y : Type*} {T N : ℕ} (s : PrivateSimulation X Y T N)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (p : AlternatingProtocol X Y T) (x : X) (y : Y) :
    (∑ z, (worldLaw s ε hε hε').pmf z *
      (if (s.fixed z.2.1 z.2.2).outputs x y z.1 = (p.transcript x y, p.transcript x y)
        then 0 else 1)) = s.error ε hε hε' p x y := by
  classical
  unfold worldLaw PrivateSimulation.error maskExpect
  simp only [Fintype.sum_prod_type, ProbDist.prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem delivered_world {X Y : Type*} {T N : ℕ} (s : PrivateSimulation X Y T N)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (∑ z, (worldLaw s ε hε hε').pmf z * (deliveredCount z.1 : ℝ)) = N * (1 - ε) := by
  rw [← mean_delivered hε hε']
  unfold worldLaw maskExpect
  simp only [Fintype.sum_prod_type, ProbDist.prod, ← mul_assoc, ← Finset.sum_mul,
    ← Finset.mul_sum, ProbDist.sum_one, mul_one]

theorem exchange_finite_bound {m N : ℕ} (s : PrivateSimulation (Fin m → Bool) (Fin m → Bool) (2*m) N)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hδ : s.Succeeds ε hε hε' (exchange m) δ) :
    2 * (m : ℝ) ≤ N * (1 - ε) + 4 * (m : ℝ) * δ := by
  classical
  let P := worldLaw s ε hε hε'
  have hmean : (∑ z, P.pmf z * exchangeFailure (s.fixed z.2.1 z.2.2) z.1) ≤ δ := by
    simp only [exchangeFailure_expectation, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have he (z : (Fin m → Bool) × (Fin m → Bool)) :
        (∑ w, P.pmf w * (if ExchangeCorrect (s.fixed w.2.1 w.2.2) w.1 z then 0 else 1)) =
          s.error ε hε hε' (exchange m) z.1 z.2 :=
      fixed_error_mean s hε hε' (exchange m) z.1 z.2
    simp_rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ∑ _ : (Fin m → Bool) × (Fin m → Bool), δ := Finset.sum_le_sum fun z _ => hδ z.1 z.2
      _ = _ := by
        simp [Fintype.card_prod, Fintype.card_fun, nsmul_eq_mul, Nat.mul_two, pow_add] <;> ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (exchange_delivery_bound (s.fixed z.2.1 z.2.2) z.1) (P.nonneg z)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul,
    show ∀ z, P.pmf z * (4 * m * exchangeFailure (s.fixed z.2.1 z.2.2) z.1) =
      4 * m * (P.pmf z * exchangeFailure (s.fixed z.2.1 z.2.2) z.1) by intro; ring,
    ← Finset.mul_sum] at hsum
  rw [delivered_world s hε hε'] at hsum
  refine hsum.trans ?_
  gcongr

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity

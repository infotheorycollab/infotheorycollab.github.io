import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryMomentWiring
import Lean.Util.CollectAxioms

/-! Closing the stationary moment identities for the explicit access-bit transition. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Square-moment and arrival-rate premises for the stationary slot identities. -/
structure AlohaSquareMoments (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ) : Prop where
  queue2 : Integrable (fun q : ℕ × ℕ => (q.1 : ℝ) ^ 2) π.toMeasure
  queue3 : Integrable (fun q : ℕ × ℕ => (q.2 : ℝ) ^ 2) π.toMeasure
  arrival2 : Integrable (fun n : ℕ => (n : ℝ) ^ 2) A2.toMeasure
  arrival3 : Integrable (fun n : ℕ => (n : ℝ) ^ 2) A3.toMeasure
  mean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2
  mean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3

private abbrev stateQ2 (q : ℕ × ℕ) : ℝ := q.1
private abbrev stateQ3 (q : ℕ × ℕ) : ℝ := q.2
private abbrev sampleQ2 (z : AlohaMomentSample) : ℝ := stateQ2 z.1.1
private abbrev sampleQ3 (z : AlohaMomentSample) : ℝ := stateQ3 z.1.1
private abbrev sampleD2 (z : AlohaMomentSample) : ℝ := alohaDepartureIndicator 1 z.1
private abbrev sampleD3 (z : AlohaMomentSample) : ℝ := alohaDepartureIndicator 2 z.1
private abbrev sampleA2 (z : AlohaMomentSample) : ℝ := z.2.1
private abbrev sampleA3 (z : AlohaMomentSample) : ℝ := z.2.2

private theorem integrable_from_square {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Integrable (fun z => f z ^ 2) μ) : Integrable f μ := by
  have hbound : Integrable (fun z => f z ^ 2 + 1) μ := hf.add (integrable_const 1)
  apply hbound.mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]
    nlinarith only [sq_nonneg (|f z| - 1), sq_abs (f z), abs_nonneg (f z)]

private theorem integrable_product_from_squares {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable (fun z => f z ^ 2) μ)
    (hg : Integrable (fun z => g z ^ 2) μ) : Integrable (fun z => f z * g z) μ := by
  have hbound : Integrable (fun z => f z ^ 2 + g z ^ 2) μ := hf.add hg
  apply hbound.mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith only [sq_nonneg (|f z| - |g z|), sq_nonneg (f z), sq_nonneg (g z), sq_abs (f z), sq_abs (g z)]

private theorem integrable_departure_square {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → AlohaServiceSample) (d : Fin 3) :
    Integrable (fun z => (alohaDepartureIndicator d (f z)) ^ 2) μ := by
  apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    unfold alohaDepartureIndicator
    split_ifs <;> norm_num

private theorem integrable_residual_product {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} {Q D A : Ω → ℝ}
    (hQ : Integrable (fun z => Q z ^ 2) μ) (hD : Integrable (fun z => D z ^ 2) μ)
    (hA : Integrable (fun z => A z ^ 2) μ) : Integrable (fun z => (Q z - D z) * A z) μ := by
  have hf : (fun z => (Q z - D z) * A z) =
      (fun z => Q z * A z) - (fun z => D z * A z) := funext fun z => sub_mul _ _ _
  rw [hf]
  exact (integrable_product_from_squares hQ hA).sub (integrable_product_from_squares hD hA)

private theorem slot_square_moments (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (h : AlohaSquareMoments P π A2 A3) :
    let μ := alohaMomentMeasure P π A2 A3
    Integrable (fun z => sampleQ2 z ^ 2) μ ∧ Integrable (fun z => sampleQ3 z ^ 2) μ ∧
    Integrable (fun z => sampleA2 z ^ 2) μ ∧ Integrable (fun z => sampleA3 z ^ 2) μ := by
  change Integrable (fun z => sampleQ2 z ^ 2) (alohaMomentMeasure P π A2 A3) ∧
    Integrable (fun z => sampleQ3 z ^ 2) (alohaMomentMeasure P π A2 A3) ∧
    Integrable (fun z => sampleA2 z ^ 2) (alohaMomentMeasure P π A2 A3) ∧
    Integrable (fun z => sampleA3 z ^ 2) (alohaMomentMeasure P π A2 A3)
  have hf : MeasurePreserving Prod.fst (alohaMomentMeasure P π A2 A3) (alohaServiceMeasure P π) :=
    measurePreserving_fst
  have hq : MeasurePreserving Prod.fst (alohaServiceMeasure P π) π.toMeasure := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd (alohaMomentMeasure P π A2 A3) (A2.toMeasure.prod A3.toMeasure) := by
    letI : IsProbabilityMeasure (alohaServiceMeasure P π) :=
      inferInstanceAs (IsProbabilityMeasure (π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
    exact measurePreserving_snd
  have ha2 : MeasurePreserving Prod.fst (A2.toMeasure.prod A3.toMeasure) A2.toMeasure := measurePreserving_fst
  have ha3 : MeasurePreserving Prod.snd (A2.toMeasure.prod A3.toMeasure) A3.toMeasure := measurePreserving_snd
  exact ⟨(hq.comp hf).integrable_comp_of_integrable h.queue2,
    (hq.comp hf).integrable_comp_of_integrable h.queue3,
    (ha2.comp hs).integrable_comp_of_integrable h.arrival2, (ha3.comp hs).integrable_comp_of_integrable h.arrival3⟩

private theorem slot_second_moment_balance {μ : Measure AlohaMomentSample} [IsFiniteMeasure μ]
    (Q R D A : AlohaMomentSample → ℝ) (r s lam : ℝ)
    (hQ : Integrable (fun z => Q z ^ 2) μ) (hD : Integrable (fun z => D z ^ 2) μ)
    (hA : Integrable (fun z => A z ^ 2) μ) (hbinary : ∀ z, D z ^ 2 = D z)
    (hmean : (∫ z, A z ∂μ) = lam)
    (hdep : (∫ z, Q z * D z ∂μ) = r * (∫ z, if R z = 0 then Q z else 0 ∂μ) +
      s * (∫ z, if 0 < R z then Q z else 0 ∂μ))
    (harr : (∫ z, (Q z - D z) * A z ∂μ) = (∫ z, Q z - D z ∂μ) * lam)
    (hstat1 : (∫ z, Q z - D z + A z ∂μ) = ∫ z, Q z ∂μ)
    (hstat2 : (∫ z, (Q z - D z + A z) ^ 2 ∂μ) = ∫ z, Q z ^ 2 ∂μ) :
    r * (∫ z, if R z = 0 then Q z else 0 ∂μ) + s * (∫ z, if 0 < R z then Q z else 0 ∂μ) =
      lam * (∫ z, Q z ∂μ) + ((∫ z, A z ^ 2 ∂μ) + lam - 2 * lam ^ 2) / 2 := by
  have hq := integrable_from_square hQ
  have hd := integrable_from_square hD
  have ha := integrable_from_square hA
  have hqd : Integrable (fun z => Q z - D z) μ := hq.sub hd
  have hdmean : (∫ z, D z ∂μ) = lam := by
    rw [integral_add hqd ha, integral_sub hq hd, hmean] at hstat1
    linarith only [hstat1]
  have hfactor : (∫ z, (Q z - D z) * A z ∂μ) = lam * ((∫ z, Q z ∂μ) - lam) := by
    rw [harr, integral_sub hq hd, hdmean, mul_comm]
  exact exact_queue_second_moment μ Q R D A r s lam hQ (integrable_product_from_squares hQ hD)
    hd (integrable_residual_product hQ hD hA) hA (ae_of_all _ hbinary) hdmean hdep hfactor hstat2

private theorem integral_incumbent (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (f : ℕ × ℕ → ℝ) :
    (∫ z, f z.1.1 ∂alohaMomentMeasure P π A2 A3) = ∫ q, f q ∂π.toMeasure := by
  rw [alohaMomentMeasure, integral_fun_fst (fun z : AlohaServiceSample => f z.1),
    alohaServiceMeasure, integral_fun_fst f]
  simp [probReal_univ]

private theorem integral_incumbent_service (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (f : AlohaServiceSample → ℝ) :
    (∫ z, f z.1 ∂alohaMomentMeasure P π A2 A3) = ∫ q, f q ∂alohaServiceMeasure P π := by
  simp [alohaMomentMeasure, integral_fun_fst, probReal_univ]

private theorem integral_arrival2 (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ) (f : ℕ → ℝ) :
    (∫ z, f z.2.1 ∂alohaMomentMeasure P π A2 A3) = ∫ n, f n ∂A2.toMeasure := by
  rw [alohaMomentMeasure, integral_fun_snd (fun a : ℕ × ℕ => f a.1), integral_fun_fst f]
  simp [alohaServiceMeasure, probReal_univ]

private theorem integral_arrival3 (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ) (f : ℕ → ℝ) :
    (∫ z, f z.2.2 ∂alohaMomentMeasure P π A2 A3) = ∫ n, f n ∂A3.toMeasure := by
  rw [alohaMomentMeasure, integral_fun_snd (fun a : ℕ × ℕ => f a.2), integral_fun_snd f]
  simp [alohaServiceMeasure, probReal_univ]

private theorem slot_second_moment_terms (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) (h : AlohaSquareMoments P π A2 A3) :
    let μ := alohaMomentMeasure P π A2 A3
    P.r2 * (∫ z, if sampleQ3 z = 0 then sampleQ2 z else 0 ∂μ) +
      P.s2 * (∫ z, if 0 < sampleQ3 z then sampleQ2 z else 0 ∂μ) =
      P.lam2 * (∫ z, sampleQ2 z ∂μ) + ((∫ z, sampleA2 z ^ 2 ∂μ) + P.lam2 - 2 * P.lam2 ^ 2) / 2 ∧
    P.r3 * (∫ z, if sampleQ2 z = 0 then sampleQ3 z else 0 ∂μ) +
      P.s3 * (∫ z, if 0 < sampleQ2 z then sampleQ3 z else 0 ∂μ) =
      P.lam3 * (∫ z, sampleQ3 z ∂μ) + ((∫ z, sampleA3 z ^ 2 ∂μ) + P.lam3 - 2 * P.lam3 ^ 2) / 2 := by
  let μ := alohaMomentMeasure P π A2 A3
  letI : IsProbabilityMeasure (alohaServiceMeasure P π) :=
    inferInstanceAs (IsProbabilityMeasure (π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((alohaServiceMeasure P π).prod (A2.toMeasure.prod A3.toMeasure)))
  obtain ⟨hq2, hq3, ha2, ha3⟩ := slot_square_moments P π A2 A3 h
  have hd2 : Integrable (fun z => sampleD2 z ^ 2) μ := integrable_departure_square Prod.fst 1
  have hd3 : Integrable (fun z => sampleD3 z ^ 2) μ := integrable_departure_square Prod.fst 2
  have hqS : MeasurePreserving Prod.fst (alohaServiceMeasure P π) π.toMeasure := measurePreserving_fst
  have h22 := integrable_product_from_squares (hqS.integrable_comp_of_integrable h.queue2)
    (integrable_departure_square (μ := alohaServiceMeasure P π) id 1)
  have h33 := integrable_product_from_squares (hqS.integrable_comp_of_integrable h.queue3)
    (integrable_departure_square (μ := alohaServiceMeasure P π) id 2)
  have hserv := aloha_diagonal_service_moments P π (integrable_from_square h.queue2)
    (integrable_from_square h.queue3) h22 h33
  have hn2 (z) : ((alohaNextQueues z).1 : ℝ) = sampleQ2 z - sampleD2 z + sampleA2 z :=
    (aloha_next_queues_real z).1
  have hn3 (z) : ((alohaNextQueues z).2 : ℝ) = sampleQ3 z - sampleD3 z + sampleA3 z :=
    (aloha_next_queues_real z).2
  have hqa2 : (∫ z, (sampleQ2 z - sampleD2 z) * sampleA2 z ∂μ) =
      (∫ z, sampleQ2 z - sampleD2 z ∂μ) * P.lam2 := by
    rw [← h.mean2]
    exact (aloha_independent_arrival_moments P π A2 A3 (fun z => stateQ2 z.1 - alohaDepartureIndicator 1 z)).1
  have hqa3 : (∫ z, (sampleQ3 z - sampleD3 z) * sampleA3 z ∂μ) =
      (∫ z, sampleQ3 z - sampleD3 z ∂μ) * P.lam3 := by
    rw [← h.mean3]
    exact (aloha_independent_arrival_moments P π A2 A3 (fun z => stateQ3 z.1 - alohaDepartureIndicator 2 z)).2.1
  refine ⟨slot_second_moment_balance sampleQ2 sampleQ3 sampleD2 sampleA2 P.r2 P.s2 P.lam2
    hq2 hd2 ha2 (fun z => (aloha_departures_exclusive z.1).2.1) ?_ ?_ hqa2 ?_ ?_,
    slot_second_moment_balance sampleQ3 sampleQ2 sampleD3 sampleA3 P.r3 P.s3 P.lam3
    hq3 hd3 ha3 (fun z => (aloha_departures_exclusive z.1).2.2) ?_ ?_ hqa3 ?_ ?_⟩
  · exact (integral_arrival2 P π A2 A3 (fun n => (n : ℝ))).trans h.mean2
  · rw [integral_incumbent_service P π A2 A3 (fun z => stateQ2 z.1 * alohaDepartureIndicator 1 z),
      integral_incumbent P π A2 A3 (fun q => if stateQ3 q = 0 then stateQ2 q else 0),
      integral_incumbent P π A2 A3 (fun q => if 0 < stateQ3 q then stateQ2 q else 0)]
    simpa [Nat.cast_pos] using hserv.1
  · simpa only [hn2] using aloha_stationary_slot_moment P π A2 A3 hinv stateQ2
  · simpa only [stateQ2, hn2] using aloha_stationary_slot_moment P π A2 A3 hinv (fun q => stateQ2 q ^ 2)
  · exact (integral_arrival3 P π A2 A3 (fun n => (n : ℝ))).trans h.mean3
  · rw [integral_incumbent_service P π A2 A3 (fun z => stateQ3 z.1 * alohaDepartureIndicator 2 z),
      integral_incumbent P π A2 A3 (fun q => if stateQ2 q = 0 then stateQ3 q else 0),
      integral_incumbent P π A2 A3 (fun q => if 0 < stateQ2 q then stateQ3 q else 0)]
    simpa [Nat.cast_pos] using hserv.2
  · simpa only [hn3] using aloha_stationary_slot_moment P π A2 A3 hinv stateQ3
  · simpa only [stateQ3, hn3] using aloha_stationary_slot_moment P π A2 A3 hinv (fun q => stateQ3 q ^ 2)

/-- The individual stationary second-moment equations, with all quantities
expressed in the actual incumbent and arrival PMFs. -/
theorem aloha_individual_second_moments (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) (h : AlohaSquareMoments P π A2 A3) :
    P.r2 * (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure) +
      P.s2 * (∫ q, if 0 < q.2 then (q.1 : ℝ) else 0 ∂π.toMeasure) =
      P.lam2 * (∫ q, (q.1 : ℝ) ∂π.toMeasure) +
        ((∫ n : ℕ, (n : ℝ) ^ 2 ∂A2.toMeasure) + P.lam2 - 2 * P.lam2 ^ 2) / 2 ∧
    P.r3 * (∫ q, if q.1 = 0 then (q.2 : ℝ) else 0 ∂π.toMeasure) +
      P.s3 * (∫ q, if 0 < q.1 then (q.2 : ℝ) else 0 ∂π.toMeasure) =
      P.lam3 * (∫ q, (q.2 : ℝ) ∂π.toMeasure) +
        ((∫ n : ℕ, (n : ℝ) ^ 2 ∂A3.toMeasure) + P.lam3 - 2 * P.lam3 ^ 2) / 2 := by
  have hm := slot_second_moment_terms P π A2 A3 hinv h
  dsimp only at hm
  rw [integral_incumbent P π A2 A3 (fun q => if stateQ3 q = 0 then stateQ2 q else 0),
    integral_incumbent P π A2 A3 (fun q => if 0 < stateQ3 q then stateQ2 q else 0),
    integral_incumbent P π A2 A3 stateQ2, integral_arrival2 P π A2 A3 (fun n => (n : ℝ) ^ 2),
    integral_incumbent P π A2 A3 (fun q => if stateQ2 q = 0 then stateQ3 q else 0),
    integral_incumbent P π A2 A3 (fun q => if 0 < stateQ2 q then stateQ3 q else 0),
    integral_incumbent P π A2 A3 stateQ3, integral_arrival3 P π A2 A3 (fun n => (n : ℝ) ^ 2)] at hm
  simpa [Nat.cast_pos] using hm

private theorem cross_moment_from_squares (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) (h : AlohaSquareMoments P π A2 A3) :
    P.s3 * (∫ q, if 0 < q.2 then (q.1 : ℝ) else 0 ∂π.toMeasure) +
      P.s2 * (∫ q, if 0 < q.1 then (q.2 : ℝ) else 0 ∂π.toMeasure) =
      P.lam3 * (∫ q, (q.1 : ℝ) ∂π.toMeasure) + P.lam2 * (∫ q, (q.2 : ℝ) ∂π.toMeasure) - P.lam2 * P.lam3 := by
  let μ := alohaMomentMeasure P π A2 A3
  letI : IsProbabilityMeasure (alohaServiceMeasure P π) :=
    inferInstanceAs (IsProbabilityMeasure (π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((alohaServiceMeasure P π).prod (A2.toMeasure.prod A3.toMeasure)))
  obtain ⟨hq2, hq3, ha2, ha3⟩ := slot_square_moments P π A2 A3 h
  have hd2 : Integrable (fun z => sampleD2 z ^ 2) μ := integrable_departure_square Prod.fst 1
  have hd3 : Integrable (fun z => sampleD3 z ^ 2) μ := integrable_departure_square Prod.fst 2
  have ha2q3 : Integrable (fun z => sampleA2 z * (sampleQ3 z - sampleD3 z)) μ := by
    simpa only [mul_comm] using integrable_residual_product hq3 hd3 ha2
  have hc := aloha_cross_moment_of_invariant P π A2 A3 hinv h.mean2 h.mean3
    (integrable_from_square hq2) (integrable_from_square hq3)
    (integrable_from_square ha2) (integrable_from_square ha3)
    (integrable_product_from_squares hq2 hq3) (integrable_product_from_squares hq2 hd3)
    (integrable_product_from_squares hd2 hq3) (integrable_residual_product hq2 hd2 ha3) ha2q3
    (integrable_product_from_squares ha2 ha3)
  rw [integral_incumbent P π A2 A3 (fun q => if 0 < stateQ3 q then stateQ2 q else 0),
    integral_incumbent P π A2 A3 (fun q => if 0 < stateQ2 q then stateQ3 q else 0),
    integral_incumbent P π A2 A3 stateQ2, integral_incumbent P π A2 A3 stateQ3] at hc
  simpa [Nat.cast_pos] using hc

/-- In the stationary slot, each arrival count is bounded by the next queue
length. Thus the cross-moment identity needs only square moments of the two
incumbent queues and the first-moment equalities identifying arrival rates. -/
theorem aloha_cross_moment_of_queue_squares (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hq2 : Integrable (fun q : ℕ × ℕ => (q.1 : ℝ)^2) π.toMeasure)
    (hq3 : Integrable (fun q : ℕ × ℕ => (q.2 : ℝ)^2) π.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) :
    P.s3 * (∫ q, if 0 < q.2 then (q.1 : ℝ) else 0 ∂π.toMeasure) +
      P.s2 * (∫ q, if 0 < q.1 then (q.2 : ℝ) else 0 ∂π.toMeasure) =
      P.lam3 * (∫ q, (q.1 : ℝ) ∂π.toMeasure) +
        P.lam2 * (∫ q, (q.2 : ℝ) ∂π.toMeasure) - P.lam2 * P.lam3 := by
  let μ := alohaMomentMeasure P π A2 A3
  letI : IsProbabilityMeasure (alohaServiceMeasure P π) :=
    inferInstanceAs (IsProbabilityMeasure (π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure))
  have hnext : MeasurePreserving alohaNextQueues μ π.toMeasure :=
    ⟨Measurable.of_discrete, (aloha_slot_measure_map P π A2 A3).trans (congrArg PMF.toMeasure hinv)⟩
  have ha : MeasurePreserving Prod.snd μ (A2.toMeasure.prod A3.toMeasure) := measurePreserving_snd
  have ha2 : MeasurePreserving Prod.fst (A2.toMeasure.prod A3.toMeasure) A2.toMeasure := measurePreserving_fst
  have ha3 : MeasurePreserving Prod.snd (A2.toMeasure.prod A3.toMeasure) A3.toMeasure := measurePreserving_snd
  have hs2 : Integrable (fun z : AlohaMomentSample => (z.2.1 : ℝ)^2) μ := by
    apply (hnext.integrable_comp_of_integrable hq2).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
      exact_mod_cast (show z.2.1 ≤ (alohaNextQueues z).1 from Nat.le_add_left _ _)
  have hs3 : Integrable (fun z : AlohaMomentSample => (z.2.2 : ℝ)^2) μ := by
    apply (hnext.integrable_comp_of_integrable hq3).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
      exact_mod_cast (show z.2.2 ≤ (alohaNextQueues z).2 from Nat.le_add_left _ _)
  exact cross_moment_from_squares P π A2 A3 hinv
    ⟨hq2, hq3, (ha2.comp ha).integrable_comp Measurable.of_discrete.aestronglyMeasurable |>.mp hs2,
      (ha3.comp ha).integrable_comp Measurable.of_discrete.aestronglyMeasurable |>.mp hs3, hm2, hm3⟩

/-- The exact asymmetric 2-homogeneous boundary moment of an invariant queue
law, obtained by eliminating the individual queue moments. -/
theorem aloha_boundary_moment_of_invariant (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) (h : AlohaSquareMoments P π A2 A3)
    (hload : P.lam2 / P.s2 = P.lam3 / P.s3) :
    P.s3 ^ 2 * P.r2 * (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure) +
      P.s2 ^ 2 * P.r3 * (∫ q, if q.1 = 0 then (q.2 : ℝ) else 0 ∂π.toMeasure) =
      P.s3 ^ 2 / 2 * ((∫ n : ℕ, (n : ℝ) ^ 2 ∂A2.toMeasure) + P.lam2 - 2 * P.lam2 ^ 2) +
      P.s2 ^ 2 / 2 * ((∫ n : ℕ, (n : ℝ) ^ 2 ∂A3.toMeasure) + P.lam3 - 2 * P.lam3 ^ 2) +
      P.s2 * P.s3 * P.lam2 * P.lam3 := by
  obtain ⟨h2, h3⟩ := aloha_individual_second_moments P π A2 A3 hinv h
  exact exact_two_homogeneous_boundary_moment P _ _ _ _ _ _ _ _ hload
    (cross_moment_from_squares P π A2 A3 hinv h) h2 h3

private def bernoulliArrivalBit (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then lam else 1 - lam)) (by
    have hnonneg (b : Bool) : 0 ≤ (if b then lam else 1 - lam) := by
      cases b
      · exact sub_nonneg.mpr h1
      · exact h0
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnonneg b), Fintype.sum_bool]
    simp)

/-- An actual Bernoulli arrival count with values zero and one. -/
def alohaBernoulliArrivals (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : PMF ℕ :=
  (bernoulliArrivalBit lam h0 h1).map Bool.toNat

/-- The Bernoulli arrival PMF has finite second moment, and its first and
second moments both equal its success probability. -/
theorem aloha_bernoulli_arrival_moments (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let A := alohaBernoulliArrivals lam h0 h1
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) A.toMeasure ∧
      (∫ n : ℕ, (n : ℝ) ∂A.toMeasure) = lam ∧ (∫ n : ℕ, (n : ℝ) ^ 2 ∂A.toMeasure) = lam := by
  let A := alohaBernoulliArrivals lam h0 h1
  let B := bernoulliArrivalBit lam h0 h1
  have hmap : A.toMeasure = B.toMeasure.map Bool.toNat :=
    (PMF.toMeasure_map Bool.toNat B Measurable.of_discrete).symm
  have hm (k : ℕ) (hk : k ≠ 0) : (∫ n : ℕ, (n : ℝ) ^ k ∂A.toMeasure) = lam := by
    rw [hmap, integral_map (Measurable.of_discrete (f := Bool.toNat)).aemeasurable
      (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ) ^ k)).aestronglyMeasurable]
    have hf : (fun b : Bool => (b.toNat : ℝ) ^ k) = ({true} : Set Bool).indicator 1 := by
      funext b
      cases b <;> simp [Bool.toNat, hk]
    rw [hf, integral_indicator_one (measurableSet_singleton true), measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
    exact ENNReal.toReal_ofReal h0
  change Integrable (fun n : ℕ => (n : ℝ) ^ 2) A.toMeasure ∧
    (∫ n : ℕ, (n : ℝ) ∂A.toMeasure) = lam ∧ (∫ n : ℕ, (n : ℝ) ^ 2 ∂A.toMeasure) = lam
  refine ⟨?_, by simpa only [pow_one] using hm 1 one_ne_zero, hm 2 (by decide)⟩
  rw [hmap]
  apply (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable).mpr
  apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun b => by cases b <;> norm_num [Function.comp_def, Bool.toNat]

private theorem symmetric_arrival_rate_le_one (P : Params3) (hstable : P.lam2 < P.s2) : P.lam2 ≤ 1 := by
  linarith [P.s3_pos, P.s2_add_s3_lt_one]

/-- The exact symmetric Bernoulli specialization for a swap-invariant queue
law under the actual access-bit transition. -/
theorem aloha_symmetric_bernoulli_moments_of_invariant (P : Params3) (π : PMF (ℕ × ℕ))
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hstable : P.lam2 < P.s2)
    (hinv : π.bind (alohaAccessBitSlotLaw P
        (alohaBernoulliArrivals P.lam2 P.hlam2_pos.le (symmetric_arrival_rate_le_one P hstable))
        (alohaBernoulliArrivals P.lam2 P.hlam2_pos.le (symmetric_arrival_rate_le_one P hstable))) = π)
    (hsymm : π.map Prod.swap = π)
    (hq2 : Integrable (fun q : ℕ × ℕ => (q.1 : ℝ) ^ 2) π.toMeasure)
    (hq3 : Integrable (fun q : ℕ × ℕ => (q.2 : ℝ) ^ 2) π.toMeasure) :
    (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure) =
      P.lam2 * (1 - P.lam2 / 2) / (P.q1 * P.p2) ∧
    (∫ q, (q.1 : ℝ) ∂π.toMeasure) =
      P.lam2 * (1 - P.p2 - (1 - P.p2 / 2) * P.lam2) / (P.q1 * P.p2 * (1 - P.p2) - P.lam2) := by
  have hprob := symmetric_arrival_rate_le_one P hstable
  let A := alohaBernoulliArrivals P.lam2 P.hlam2_pos.le hprob
  obtain ⟨ha, hmean, hsq⟩ := aloha_bernoulli_arrival_moments P.lam2 P.hlam2_pos.le hprob
  have hm : AlohaSquareMoments P π A A := ⟨hq2, hq3, ha, ha, hmean, hmean.trans hl.symm⟩
  have hswap (f : ℕ × ℕ → ℝ) : (∫ q, f q.swap ∂π.toMeasure) = ∫ q, f q ∂π.toMeasure := by
    rw [← integral_map (Measurable.of_discrete (f := Prod.swap)).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable, PMF.toMeasure_map _ _ Measurable.of_discrete, hsymm]
  have hc := cross_moment_from_squares P π A A hinv hm
  have hswapMean : (∫ q, (q.2 : ℝ) ∂π.toMeasure) = ∫ q, (q.1 : ℝ) ∂π.toMeasure :=
    hswap (fun q => (q.1 : ℝ))
  have hswapBusy : (∫ q, if 0 < q.1 then (q.2 : ℝ) else 0 ∂π.toMeasure) =
      ∫ q, if 0 < q.2 then (q.1 : ℝ) else 0 ∂π.toMeasure :=
    hswap (fun q => if 0 < q.2 then (q.1 : ℝ) else 0)
  rw [hswapMean, hswapBusy] at hc
  have h2 := (aloha_individual_second_moments P π A A hinv hm).1
  rw [hsq] at h2
  have hgated (p : ℕ × ℕ → Prop) [DecidablePred p] :
      Integrable (fun q => if p q then (q.1 : ℝ) else 0) π.toMeasure := by
    apply (integrable_from_square hq2).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun q => by
      have hq : 0 ≤ (q.1 : ℝ) := Nat.cast_nonneg _
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hq, hq]
  have hpart : (∫ q, if 0 < q.2 then (q.1 : ℝ) else 0 ∂π.toMeasure) +
      (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure) = ∫ q, (q.1 : ℝ) ∂π.toMeasure := by
    rw [← integral_add (hgated (fun q => 0 < q.2)) (hgated (fun q => q.2 = 0))]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by by_cases hq : q.2 = 0 <;> simp [hq, Nat.pos_iff_ne_zero]
  exact exact_symmetric_bernoulli_moments P hp hl hstable _ _ _ hpart hc h2

open Lean Elab Command in
run_cmd do
  for n in [``aloha_individual_second_moments, ``aloha_cross_moment_of_queue_squares,
      ``aloha_boundary_moment_of_invariant,
      ``aloha_bernoulli_arrival_moments, ``aloha_symmetric_bernoulli_moments_of_invariant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

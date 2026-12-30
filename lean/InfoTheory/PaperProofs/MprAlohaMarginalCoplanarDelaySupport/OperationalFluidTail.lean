import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalFluidBalance
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidPathExtraction
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidMartingaleTail
import Lean.Util.CollectAxioms

/-! Actual persistent-access queue tails at fluid scale. -/

noncomputable section

open MeasureTheory Set Filter Finset
open scoped Topology BigOperators MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem mpr_gridError_nonneg (r T : ℝ) (hr : 0 < r) (M : ℕ → ℝ) :
    0 ≤ mprGridError r T M := by
  unfold mprGridError
  apply div_nonneg _ hr.le
  have hzero : (0 : ℕ) ∈ range (⌈r * T⌉₊ + 1 + 1) := mem_range.mpr (by omega)
  exact (abs_nonneg (M 0)).trans (Finset.le_sup' (fun k => |M k|) hzero)

/-- The persistent queue's potential, divided by its initial potential, converges
to zero in probability after the integer number of slots dictated by the fluid time. -/
theorem mpr_persistent_terminal_tail {N : ℕ} [NeZero N] (C : MprChannel N)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hA : (MarginalProfile.ofChannel C hpos hmono).CondA)
    (hB : (MarginalProfile.ofChannel C hpos hmono).CondB)
    (arrivals : PMF (Fin N → ℕ)) (hArr : ∀ i : Fin N,
      MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure)
    (hδ : 0 < 1 - (MarginalProfile.ofChannel C hpos hmono).lyapV
      (fun i => ∫ a, (a i : ℝ) ∂arrivals.toMeasure))
    (q : ℕ → Fin N → ℕ)
    (hr : ∀ j, 1 ≤ (MarginalProfile.ofChannel C hpos hmono).lyapV (fun i => (q j i : ℝ)))
    (hrAtTop : Tendsto (fun j => (MarginalProfile.ofChannel C hpos hmono).lyapV
      (fun i => (q j i : ℝ))) atTop atTop) :
    let P := MarginalProfile.ofChannel C hpos hmono
    let lam := fun i => ∫ a, (a i : ℝ) ∂arrivals.toMeasure
    let T := 2 / (1 - P.lyapV lam)
    let r := fun j => P.lyapV (fun i => (q j i : ℝ))
    let n := fun j => ⌊r j * T⌋₊
    let hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1 := fun _ => ⟨zero_le_one, le_rfl⟩
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
      (mprQueueLawFrom C arrivals (fun _ => 1) hp (q j) (n j)).toMeasure.real
        {Q | ε < P.lyapV (fun i => (Q i : ℝ)) / r j}) atTop (𝓝 0) := by
  let P := MarginalProfile.ofChannel C hpos hmono
  let lam (i : Fin N) := ∫ a, (a i : ℝ) ∂arrivals.toMeasure
  let T := 2 / (1 - P.lyapV lam)
  let r (j : ℕ) := P.lyapV (fun i => (q j i : ℝ))
  let L (j : ℕ) := ⌈r j * T⌉₊ + 1
  let n (j : ℕ) := ⌊r j * T⌋₊
  let τ (j : ℕ) := (n j : ℝ) / r j
  let hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  let law (j : ℕ) := mprHistoryLaw C arrivals (fun _ => 1) hp (q j) (L j)
  let μ (j : ℕ) := (law j).toMeasure
  letI : ∀ j, IsProbabilityMeasure (μ j) := fun j =>
    show IsProbabilityMeasure (law j).toMeasure from inferInstance
  letI : ∀ j, IsFiniteMeasure (μ j) := fun j =>
    show IsFiniteMeasure (law j).toMeasure from inferInstance
  have hT : 0 < T := div_pos (by norm_num) hδ
  have hR (j : ℕ) : 0 < r j := zero_lt_one.trans_le (hr j)
  have hL (j : ℕ) : (L j : ℝ) ≤ r j * (T + 2) := by
    have h := Nat.ceil_lt_add_one (mul_nonneg (hR j).le hT.le)
    simp only [L, Nat.cast_add, Nat.cast_one]
    nlinarith only [h, hr j]
  have hτ (j : ℕ) : τ j ∈ Set.Icc 0 T := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hR j).le,
      (div_le_iff₀ (hR j)).2 ?_⟩
    simpa only [mul_comm T] using Nat.floor_le (mul_nonneg (hR j).le hT.le)
  have hτlim : Tendsto τ atTop (𝓝 T) := by
    have hlo (j : ℕ) : T - (r j)⁻¹ ≤ τ j := by
      apply (le_div_iff₀ (hR j)).2
      rw [sub_mul, inv_mul_cancel₀ (hR j).ne']
      linarith only [Nat.lt_floor_add_one (r j * T)]
    have hInv := tendsto_inv_atTop_zero.comp hrAtTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := T)).sub hInv)
      tendsto_const_nhds hlo (fun j => (hτ j).2)
  let M (i : Fin N) (j k : ℕ) (h : List (MprSlot N)) :=
    mprArrivalError (L j) (fun a => (a i : ℝ)) (lam i) k h -
      mprReceptionError C (q j) (L j) i k h
  let F (j : ℕ) := mprHistoryFiltration N (L j)
  let B (i : Fin N) := ∫ a, ((a i : ℝ) - lam i) ^ 2 ∂arrivals.toMeasure
  have hM (i : Fin N) (j : ℕ) :
      Martingale (M i j) (F j) (μ j) ∧ (∀ k : ℕ, MemLp (M i j k) 2 (μ j)) ∧
        ∀ k : ℕ, (∫ h, M i j k h ^ 2 ∂μ j) ≤ (2 * (B i + 1)) * (k : ℝ) := by
    obtain ⟨hMA, hA₂, hAv⟩ := mpr_arrivalError_martingale C arrivals (fun _ => 1) hp
      (q j) (L j) (fun a => (a i : ℝ)) (hArr i)
    obtain ⟨hMD, hD₂, hDv⟩ := mpr_receptionError_martingale C arrivals hp (q j) (L j) i
    refine ⟨hMA.sub hMD, fun k => (hA₂ k).sub (hD₂ k), fun k => ?_⟩
    let a := mprArrivalError (L j) (fun x => (x i : ℝ)) (lam i) k
    let d := mprReceptionError C (q j) (L j) i k
    have ha : Integrable (fun h => a h ^ 2) (μ j) := (hA₂ k).integrable_sq
    have hd : Integrable (fun h => d h ^ 2) (μ j) := (hD₂ k).integrable_sq
    have hbd : Integrable (fun h => 2 * (a h ^ 2 + d h ^ 2)) (μ j) :=
      (ha.add hd).const_mul 2
    calc
      _ ≤ ∫ h, 2 * (a h ^ 2 + d h ^ 2) ∂μ j :=
        integral_mono ((hA₂ k).sub (hD₂ k)).integrable_sq hbd
          (fun h => by dsimp [M, a, d]; nlinarith [sq_nonneg (a h + d h)])
      _ = 2 * ((∫ h, a h ^ 2 ∂μ j) + ∫ h, d h ^ 2 ∂μ j) := by
        rw [integral_const_mul, integral_add ha hd]
      _ ≤ _ := by
        have h₁ : (∫ h, a h ^ 2 ∂μ j) ≤ B i * (k : ℝ) := hAv k
        have h₂ : (∫ h, d h ^ 2 ∂μ j) ≤ (k : ℝ) := hDv k
        linarith only [h₁, h₂]
  let E (i : Fin N) (j : ℕ) (h : List (MprSlot N)) := mprGridError (r j) T (fun k => M i j k h)
  have hEtail (i : Fin N) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun j => (μ j).real {h | ε < E i j h}) atTop (𝓝 0) := by
    have hC : 0 ≤ 2 * (B i + 1) := by
      have : 0 ≤ B i := integral_nonneg (fun _ => sq_nonneg _)
      positivity
    have hscaled := scaled_martingale_tail_tendsto μ F (M i) L r hR hrAtTop
      (fun j => mpr_martingale_square_submartingale (μ j) (F j) (M i j)
        (hM i j).1 (hM i j).2.1) hC hε hL (fun j => (hM i j).2.2 (L j))
    convert hscaled using 1
    ext j
    congr 1
    ext h
    exact mpr_gridError_tail_iff (r j) T ε (hR j) _
  let err (j : ℕ) (h : List (MprSlot N)) := mprRecordedFluidError C (q j) (L j) h lam (r j)
  let error (j : ℕ) (h : List (MprSlot N)) :=
    univ.sup' (univ_nonempty : (univ : Finset (Fin N)).Nonempty) (fun i => E i j h)
  have he0 (j : ℕ) (h : List (MprSlot N)) : 0 ≤ error j h := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin N))
    exact (mpr_gridError_nonneg (r j) T (hR j) (fun k => M i j k h)).trans
      (Finset.le_sup' (fun k : Fin N => E k j h) (mem_univ i))
  have heBound (j : ℕ) (h : List (MprSlot N)) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖err j h t‖ ≤ error j h := by
    apply (pi_norm_le_iff_of_nonneg (he0 j h)).2
    intro i
    rw [Real.norm_eq_abs]
    have hb : |err j h t i| ≤ E i j h :=
      mpr_gridInterpolate_abs_le_gridError (r j) T (hR j) (fun k => M i j k h) t ht
    exact hb.trans (Finset.le_sup' (fun k : Fin N => E k j h) (mem_univ i))
  have herror (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun j => (μ j).real {h | ε < error j h}) atTop (𝓝 0) := by
    have hs (j : ℕ) : {h | ε < error j h} ⊆ ⋃ i : Fin N, {h | ε < E i j h} := by
      intro h hh
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
        (univ_nonempty : (univ : Finset (Fin N)).Nonempty) (fun i => E i j h)
      have hEq : error j h = E i j h := hi
      change ε < error j h at hh
      rw [hEq] at hh
      exact Set.mem_iUnion.mpr ⟨i, hh⟩
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun j => (measureReal_mono (hs j)).trans (measureReal_iUnion_fintype_le _))
      (by simpa using tendsto_finsetSum univ (fun i _ => hEtail i ε hε))
  let Q (j : ℕ) (h : List (MprSlot N)) := mprRecordedFluidQueue (q j) (L j) h (r j)
  let Srun (j : ℕ) (h : List (MprSlot N)) := mprRecordedActive (q j) (L j) h
  let good (j : ℕ) (h : List (MprSlot N)) := h ∈ (law j).support
  have hv (S : Finset (Fin N)) (i : Fin N) : P.vertex S i = C.vertex S i :=
    (C.vertex_eq_marginal S i).symm
  have hinit (j : ℕ) (h : List (MprSlot N)) (hh : good j h) :
      P.lyapV (Q j h 0) = 1 := by
    have he : Q j h 0 = (r j)⁻¹ • (fun i => (q j i : ℝ)) := by
      funext i
      simp only [Q]
      rw [mpr_recordedFluidQueue_initial C arrivals _ hp (q j) (L j) h hh,
        div_eq_mul_inv, mul_comm] <;> rfl
    rw [he, mpr_lyapV_smul P _ _ (inv_nonneg.mpr (hR j).le)]
    exact inv_mul_cancel₀ (hR j).ne'
  have hbal (j : ℕ) (h : List (MprSlot N)) (hh : good j h) (t : ℝ)
      (ht : t ∈ Set.Icc 0 T) (i : Fin N) :
      Q j h t i = Q j h 0 i + lam i * t -
        (∑ S, P.vertex S i * mprGridOccupation (r j) (Srun j h) S t) + err j h t i := by
    have hN : ⌊r j * t⌋₊ + 1 ≤ L j :=
      Nat.succ_le_succ ((Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (hR j).le)).trans
        (Nat.floor_le_ceil _))
    simp only [Q]
    rw [mpr_persistent_fluid_balance C arrivals hp (q j) (L j) h hh lam (r j) (hR j) t i hN,
      mpr_recordedFluidQueue_initial C arrivals _ hp (q j) (L j) h hh]
    simp only [hv, Srun, err]
  have htail := mpr_fluid_terminal_tail μ P hA hB lam hδ r hR hrAtTop Srun Q err error
    good (fun j => mpr_history_ae_support (law j)) hinit
    (fun j h _ t ht i => mpr_recordedFluidQueue_nonneg (q j) (L j) h (r j) (hR j) t ht.1 i)
    hbal he0 heBound herror
    (fun j h _ k i => mpr_recordedFluidQueue_active (q j) (L j) h (r j) (hR j) k i)
    τ hτ hτlim
  change ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
    (mprQueueLawFrom C arrivals (fun _ => 1) hp (q j) (n j)).toMeasure.real
      {Q : Fin N → ℕ | ε < P.lyapV (fun i => (Q i : ℝ)) / r j}) atTop (𝓝 0)
  intro ε hε
  convert htail ε hε using 1
  ext j
  have hm : (law j).map (mprRecordedQueue (q j) (L j) (n j)) =
      mprQueueLawFrom C arrivals (fun _ => 1) hp (q j) (n j) := by
    let k := L j - n j
    have hle : n j ≤ L j := (Nat.floor_le_ceil _).trans (Nat.le_succ _)
    have hL' : n j + k = L j := by dsimp only [k]; omega
    change (law j).map (mprHistoryQueue (q j) ∘ List.drop k) = _
    rw [← PMF.map_comp]
    have hm' := mprHistoryLaw_map_drop C arrivals (fun _ => 1) hp (q j) k (n j)
    rw [hL'] at hm'
    simp only [law]
    rw [hm', mprHistoryLaw_map_queue]
  have he (h : List (MprSlot N)) :
      P.lyapV (Q j h (τ j)) = P.lyapV (fun i => (mprRecordedQueue (q j) (L j) (n j) h i : ℝ)) / r j := by
    have heq : Q j h (τ j) =
        (r j)⁻¹ • (fun i => (mprRecordedQueue (q j) (L j) (n j) h i : ℝ)) := by
      funext i
      simp only [Q, τ]
      rw [mprRecordedFluidQueue, mpr_gridInterpolate_grid (r j) (hR j),
        div_eq_mul_inv, mul_comm] <;> rfl
    rw [heq, mpr_lyapV_smul P _ _ (inv_nonneg.mpr (hR j).le), div_eq_mul_inv, mul_comm]
  have hEvent :
      mprRecordedQueue (q j) (L j) (n j) ⁻¹'
          {X : Fin N → ℕ | ε < P.lyapV (fun i => (X i : ℝ)) / r j} =
        {h : List (MprSlot N) | ε < P.lyapV (Q j h (τ j))} := by
    ext h
    change (ε < P.lyapV (fun i => (mprRecordedQueue (q j) (L j) (n j) h i : ℝ)) / r j) ↔
      ε < P.lyapV (Q j h (τ j))
    rw [he h]
  rw [← hm]
  simp only [μ]
  rw [measureReal_def, measureReal_def,
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete, hEvent]

open Lean Elab Command in
run_cmd do
  for n in #[``mpr_persistent_terminal_tail] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

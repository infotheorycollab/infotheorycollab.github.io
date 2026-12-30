import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalDynamics
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSnapshot
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ConvexityAndSync
import Lean.Util.CollectAxioms

/-! Stationary snapshots approaching a point of the closed operational stability region. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem mpr_positive_arrival_mass_le_mean (A : PMF ℕ)
    (hInt : Integrable (fun a : ℕ => (a : ℝ)) A.toMeasure) :
    A.toMeasure.real {a | 0 < a} ≤ ∫ a : ℕ, (a : ℝ) ∂A.toMeasure := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet {a : ℕ | 0 < a})]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete) hInt
  intro a
  by_cases ha : 0 < a
  · have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt ha)
    simpa [ha] using ha'
  · simp [ha]

private theorem mpr_zero_arrival_mass (A : PMF ℕ) :
    A.toMeasure.real {a | a = 0} = 1 - A.toMeasure.real {a | 0 < a} := by
  have he : {a : ℕ | a = 0} = {a : ℕ | 0 < a}ᶜ := by ext a; simp
  rw [he, probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- The closure and non-rare-arrival hypotheses produce the exact stationary
snapshots used by the synchronization arguments. -/
theorem mpr_stationary_seq_of_mem {N : ℕ} (C : MprChannel N)
    (A : (Fin N → ℝ) → Fin N → PMF ℕ)
    (hInt : ∀ (lam : Fin N → ℝ), (∀ i, 0 ≤ lam i) →
      ∀ i, Integrable (fun a : ℕ => (a : ℝ)) (A lam i).toMeasure)
    (hMean : ∀ (lam : Fin N → ℝ), (∀ i, 0 ≤ lam i) →
      ∀ i, (∫ a : ℕ, (a : ℝ) ∂(A lam i).toMeasure) = lam i)
    (hNonrare : ∀ (lams : ℕ → Fin N → ℝ) (lam : Fin N → ℝ) (i : Fin N),
      (∀ n j, 0 ≤ lams n j) → Tendsto lams atTop (𝓝 lam) → 0 < lam i →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ (A (lams n) i).toMeasure.real {a | 0 < a})
    (lamStar : Fin N → ℝ) (U : Finset (Fin N))
    (hmem : lamStar ∈ mprUnionRegion C (fun lam => mprProductArrivals (A lam)))
    (hpos : ∀ i ∈ U, 0 < lamStar i) :
    ∃ (lamSeq : ℕ → Fin N → ℝ) (pSeq : ℕ → Fin N → ℝ)
      (snap : ∀ n, StationaryAlohaSnapshot C (pSeq n) (lamSeq n))
      (rhoPosLim rhoZeroLim : Fin N → ℝ),
      Tendsto lamSeq atTop (𝓝 lamStar) ∧
      (∀ n i, pSeq n i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i ∈ U, 0 < rhoPosLim i ∧
        Tendsto (fun n => (snap n).rhoPos i) atTop (𝓝 (rhoPosLim i))) ∧
      (∀ i ∈ U, lamStar i < 1 → 0 < rhoZeroLim i ∧
        Tendsto (fun n => (snap n).rhoZero i) atTop (𝓝 (rhoZeroLim i))) := by
  classical
  rw [mpr_unionRegion_eq_stableRates, mem_closure_iff_seq_limit] at hmem
  obtain ⟨rates, hstable, hlim⟩ := hmem
  have hex (n : ℕ) : ∃ (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
      (π : PMF (Fin N → ℕ)), (∀ i, 0 ≤ rates n i) ∧
      π.bind (mprQueueKernel C (mprProductArrivals (A (rates n))) p hp) = π := by
    obtain ⟨p, hn, hp, hv⟩ := Set.mem_iUnion.mp (hstable n)
    obtain ⟨π, hInv⟩ := mpr_stableAt_has_invariant C _ p hp hv
    exact ⟨p, hp, π, hn, hInv⟩
  choose p hp π hn hInv using hex
  let ρ (n : ℕ) (i : Fin N) := (A (rates n) i).toMeasure.real {a | 0 < a}
  have hcompact : IsCompact (Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hbound (n : ℕ) : ρ n ∈ Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1) := by
    intro i _
    exact ⟨ENNReal.toReal_nonneg, by
      simpa [ρ] using (measureReal_mono (Set.subset_univ {a : ℕ | 0 < a})
        (μ := (A (rates n) i).toMeasure))⟩
  obtain ⟨ρStar, _, φ, hφ, hρ⟩ := hcompact.tendsto_subseq hbound
  have hRateLim : Tendsto (rates ∘ φ) atTop (𝓝 lamStar) := hlim.comp hφ.tendsto_atTop
  let snap (n : ℕ) : StationaryAlohaSnapshot C (p (φ n)) (rates (φ n)) :=
    mpr_stationary_snapshot C (A (rates (φ n))) (π (φ n)) (p (φ n)) (hp (φ n)) (hInv (φ n))
      (fun i => mpr_productArrivals_integrable_coordinate _ _ (hInt _ (hn (φ n)) i))
      (rates (φ n)) (fun i =>
        (mpr_productArrivals_mean_coordinate _ _).trans (hMean _ (hn (φ n)) i))
  refine ⟨rates ∘ φ, p ∘ φ, snap, ρStar, (fun i => 1 - ρStar i), hRateLim,
    fun n i => hp (φ n) i, ?_, ?_⟩
  · intro i hi
    have hρi := tendsto_pi_nhds.mp hρ i
    obtain ⟨ε, hε, hev⟩ := hNonrare (rates ∘ φ) lamStar i
      (fun n j => hn (φ n) j) hRateLim (hpos i hi)
    exact ⟨lt_of_lt_of_le hε (ge_of_tendsto hρi hev), hρi⟩
  · intro i _ hi
    have hρi := tendsto_pi_nhds.mp hρ i
    have hle : ρStar i ≤ lamStar i := by
      refine le_of_tendsto_of_tendsto' hρi (tendsto_pi_nhds.mp hRateLim i) fun n => ?_
      exact (mpr_positive_arrival_mass_le_mean (A (rates (φ n)) i)
        (hInt _ (hn (φ n)) i)).trans_eq (hMean _ (hn (φ n)) i)
    refine ⟨by linarith only [hi, hle], ?_⟩
    change Tendsto (fun n => (A (rates (φ n)) i).toMeasure.real {a | a = 0})
      atTop (𝓝 (1 - ρStar i))
    simp_rw [mpr_zero_arrival_mass]
    exact tendsto_const_nhds.sub hρi

/-- Flow balance, concentration on the exposed face, and the synchronization
obstruction for a sequence of actual invariant MPR queue laws. -/
theorem lemma2_actual_stationary_synchronization {N : ℕ} (hN : 2 ≤ N)
    (C : MprChannel N) (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (A : ℕ → Fin N → PMF ℕ) (π : ℕ → PMF (Fin N → ℕ))
    (p lam : ℕ → Fin N → ℝ) (hp : ∀ n i, p n i ∈ Set.Icc 0 1)
    (hInv : ∀ n, (π n).bind
      (mprQueueKernel C (mprProductArrivals (A n)) (p n) (hp n)) = π n)
    (hInt : ∀ n i, Integrable (fun a : ℕ => (a : ℝ)) (A n i).toMeasure)
    (hMean : ∀ n i, (∫ a : ℕ, (a : ℝ) ∂(A n i).toMeasure) = lam n i)
    (lamStar rhoPos rhoZero c : Fin N → ℝ)
    (hLam : Tendsto lam atTop (𝓝 lamStar)) (hLamPos : ∀ i, 0 < lamStar i)
    (hPos : ∀ i, 0 < rhoPos i ∧ Tendsto
      (fun n => (A n i).toMeasure.real {a | 0 < a}) atTop (𝓝 (rhoPos i)))
    (hZero : ∀ i, 0 < rhoZero i ∧ Tendsto
      (fun n => (A n i).toMeasure.real {a | a = 0}) atTop (𝓝 (rhoZero i)))
    (hc : ∀ S : Finset (Fin N), (∑ i, c i * C.vertex S i) ≤ 1)
    (heq : (∑ i, c i * lamStar i) = 1) :
    let F := Finset.univ.filter (fun S : Finset (Fin N) => (∑ i, c i * C.vertex S i) = 1)
    let w (n : ℕ) (S : Finset (Fin N)) :=
      (mprSlotLaw C (mprProductArrivals (A n)) (π n) (p n) (hp n)).toMeasure.real
        {z | mprSlotTransmit z = S}
    (∀ n i, lam n i = ∑ S, w n S * C.vertex S i) ∧
    Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), w n S) atTop (𝓝 0) ∧
    Finset.univ ∈ F ∧
    (∀ (j k : Fin N), j ≠ k → (∀ S ∈ F, j ∈ S ↔ k ∈ S) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ wStar : Finset (Fin N) → ℝ,
      Tendsto (w ∘ φ) atTop (𝓝 wStar) →
      ¬ ((0 < ∑ S ∈ F.filter (fun S => j ∈ S ∧ k ∈ S), wStar S) ∧
        (0 < ∑ S ∈ F.filter (fun S => j ∉ S ∧ k ∉ S), wStar S))) := by
  classical
  dsimp only
  let F := Finset.univ.filter (fun S : Finset (Fin N) => (∑ i, c i * C.vertex S i) = 1)
  let snap (n : ℕ) := mpr_stationary_snapshot C (A n) (π n) (p n) (hp n) (hInv n)
    (fun i => mpr_productArrivals_integrable_coordinate _ _ (hInt n i)) (lam n)
    (fun i => (mpr_productArrivals_mean_coordinate _ _).trans (hMean n i))
  have htypeI : Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), (snap n).w S)
      atTop (𝓝 0) ∧ Finset.univ ∈ F := by
    have h := lemma2_typeI_subsystem hN C hpos hmono Finset.univ c (fun S _ => hc S)
      lam lamStar p snap rhoPos hLam (fun i _ => hLamPos i)
      (fun i hi => (hi (Finset.mem_univ i)).elim) hp (fun i _ => hPos i) heq
    simpa only [F, Finset.subset_univ, true_and] using h
  refine ⟨fun n i => (snap n).flow_balance i, htypeI.1, htypeI.2, ?_⟩
  intro j k hjk hsync φ hφ wStar hw hboth
  exact lemma2_typeII_no_sync_pair C F j k hjk hsync (lam ∘ φ) (p ∘ φ)
    (fun n => snap (φ n)) (rhoPos j) (rhoZero k) (hPos j).1 (hZero k).1
    ((hPos j).2.comp hφ.tendsto_atTop) ((hZero k).2.comp hφ.tendsto_atTop)
    (fun n i => hp (φ n) i) (htypeI.1.comp hφ.tendsto_atTop) wStar hw hboth.1 hboth.2

/-- An exposed face requiring simultaneous use of two perfectly synchronized
transmission statuses excludes the rate from the actual closed union. -/
theorem lemma2_actual_typeII_exclusion {N : ℕ} (C : MprChannel N)
    (A : (Fin N → ℝ) → Fin N → PMF ℕ)
    (hInt : ∀ (lam : Fin N → ℝ), (∀ i, 0 ≤ lam i) →
      ∀ i, Integrable (fun a : ℕ => (a : ℝ)) (A lam i).toMeasure)
    (hMean : ∀ (lam : Fin N → ℝ), (∀ i, 0 ≤ lam i) →
      ∀ i, (∫ a : ℕ, (a : ℝ) ∂(A lam i).toMeasure) = lam i)
    (hNonrare : ∀ (lams : ℕ → Fin N → ℝ) (lam : Fin N → ℝ) (i : Fin N),
      (∀ n j, 0 ≤ lams n j) → Tendsto lams atTop (𝓝 lam) → 0 < lam i →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ (A (lams n) i).toMeasure.real {a | 0 < a})
    (lamStar c : Fin N → ℝ) (hpos : ∀ i, 0 < lamStar i) (hlt : ∀ i, lamStar i < 1)
    (hc : ∀ S : Finset (Fin N), (∑ i, c i * C.vertex S i) ≤ 1)
    (heq : (∑ i, c i * lamStar i) = 1) (j k : Fin N) (hjk : j ≠ k) :
    let F := Finset.univ.filter (fun S : Finset (Fin N) => (∑ i, c i * C.vertex S i) = 1)
    (∀ S ∈ F, j ∈ S ↔ k ∈ S) →
    (∀ w : Finset (Fin N) → ℝ, (∀ S, 0 ≤ w S) → (∑ S, w S) = 1 →
      (∀ S, S ∉ F → w S = 0) →
      (∀ i, lamStar i = ∑ S, w S * C.vertex S i) →
      (0 < ∑ S ∈ F.filter (fun S => j ∈ S ∧ k ∈ S), w S) ∧
      (0 < ∑ S ∈ F.filter (fun S => j ∉ S ∧ k ∉ S), w S)) →
    lamStar ∉ mprUnionRegion C (fun lam => mprProductArrivals (A lam)) := by
  classical
  dsimp only
  intro hsync hrep hmem
  let F := Finset.univ.filter (fun S : Finset (Fin N) => (∑ i, c i * C.vertex S i) = 1)
  obtain ⟨lam, p, snap, ρP, ρZ, hLam, hp, hPos, hZero⟩ :=
    mpr_stationary_seq_of_mem C A hInt hMean hNonrare lamStar Finset.univ hmem (fun i _ => hpos i)
  have hoff : Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), (snap n).w S)
      atTop (𝓝 0) := by
    have hoffU : Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ (Finset.univ : Finset (Fin N))),
        (snap n).w S) atTop (𝓝 0) := by simp
    simpa only [F, Finset.subset_univ, true_and] using
      lemma2_off_face_vanishes C Finset.univ c (fun S _ => hc S) lam lamStar p snap hLam heq hoffU
  have hcomp : IsCompact (Set.univ.pi (fun _ : Finset (Fin N) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hw (n : ℕ) : (snap n).w ∈ Set.univ.pi (fun _ : Finset (Fin N) => Set.Icc (0 : ℝ) 1) := by
    intro S _
    refine ⟨(snap n).w_nonneg S, ?_⟩
    exact (Finset.single_le_sum (fun T _ => (snap n).w_nonneg T) (Finset.mem_univ S)).trans_eq
      (snap n).w_sum_one
  obtain ⟨wStar, hwStar, φ, hφ, hT⟩ := hcomp.tendsto_subseq hw
  have hφAtTop := hφ.tendsto_atTop
  have hnn (S : Finset (Fin N)) : 0 ≤ wStar S := (hwStar S (Set.mem_univ S)).1
  have hsum : (∑ S, wStar S) = 1 := by
    have hh : Tendsto (fun n => ∑ S : Finset (Fin N), (snap (φ n)).w S) atTop
        (𝓝 (∑ S : Finset (Fin N), wStar S)) :=
      tendsto_finset_sum' Finset.univ fun S _ => (tendsto_pi_nhds.mp hT) S
    have he : (fun n => ∑ S : Finset (Fin N), (snap (φ n)).w S) = fun _ => 1 :=
      funext fun n => (snap (φ n)).w_sum_one
    rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hout (S : Finset (Fin N)) (hS : S ∉ F) : wStar S = 0 := by
    have hlim : Tendsto (fun n => (snap (φ n)).w S) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => (snap (φ n)).w_nonneg S) _ (hoff.comp hφAtTop)
      intro n
      exact Finset.single_le_sum (fun T _ => (snap (φ n)).w_nonneg T)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
    exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hT) S) hlim
  have hflow (i : Fin N) : lamStar i = ∑ S, wStar S * C.vertex S i := by
    have hlim : Tendsto (fun n => lam (φ n) i) atTop (𝓝 (lamStar i)) :=
      ((tendsto_pi_nhds.mp hLam) i).comp hφAtTop
    have hh : Tendsto (fun n => ∑ S, (snap (φ n)).w S * C.vertex S i) atTop
        (𝓝 (∑ S, wStar S * C.vertex S i)) :=
      tendsto_finset_sum' Finset.univ fun S _ => ((tendsto_pi_nhds.mp hT) S).mul_const (C.vertex S i)
    have he : (fun n => lam (φ n) i) =
        fun n => ∑ S, (snap (φ n)).w S * C.vertex S i :=
      funext fun n => (snap (φ n)).flow_balance i
    rw [he] at hlim
    exact tendsto_nhds_unique hlim hh
  obtain ⟨hOn, hOff⟩ := hrep wStar hnn hsum hout hflow
  exact lemma2_typeII_no_sync_pair C F j k hjk hsync (lam ∘ φ) (p ∘ φ)
    (fun n => snap (φ n)) (ρP j) (ρZ k) (hPos j (Finset.mem_univ j)).1 (hZero k (Finset.mem_univ k) (hlt k)).1
    ((hPos j (Finset.mem_univ j)).2.comp hφAtTop) ((hZero k (Finset.mem_univ k) (hlt k)).2.comp hφAtTop)
    (fun n => hp (φ n)) (hoff.comp hφAtTop) wStar hT hOn hOff

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_stationary_seq_of_mem, ``lemma2_actual_stationary_synchronization,
      ``lemma2_actual_typeII_exclusion] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

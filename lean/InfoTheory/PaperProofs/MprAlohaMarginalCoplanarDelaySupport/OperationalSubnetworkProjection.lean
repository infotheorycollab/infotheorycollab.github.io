import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalInterfererStationarity
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererCoinProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueConvergence
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OrderedPmfLimit
import Lean.Util.CollectAxioms

/-! Projecting an operational network to a group of autonomously serviced users. -/

open Set Finset Filter MeasureTheory unitInterval
open scoped Topology BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- The decoded subset as observed by the designated subnetwork. -/
def mprRestrictPacketSet {M N : ℕ} (f : Fin M ↪ Fin N) (S : Finset (Fin N)) : Finset (Fin M) :=
  Finset.univ.filter fun i => f i ∈ S

@[simp] theorem mpr_mem_restrict_packet_set {M N : ℕ} (f : Fin M ↪ Fin N) (S : Finset (Fin N))
    (i : Fin M) : i ∈ mprRestrictPacketSet f S ↔ f i ∈ S := by
  simp [mprRestrictPacketSet]

theorem mpr_restrict_transmit_set {M N : ℕ} (f : Fin M ↪ Fin N)
    (Q : Fin N → ℕ) (B : Fin N → Bool) :
    mprRestrictPacketSet f (mprTransmitSet Q B) = mprTransmitSet (Q ∘ f) (B ∘ f) := by
  ext i
  simp

private theorem mpr_restrict_atom_pattern {M N : ℕ} {X : Type*} [Inhabited X]
    (f : Fin M ↪ Fin N) (y : Fin M → X) :
    ∃ t : Fin N → X, (∀ i, t (f i) = y i) ∧
      {x : Fin N → X | x ∘ f = y} = {x | ∀ j ∈ Finset.univ.map f, x j = t j} := by
  classical
  let t (j : Fin N) := if h : j ∈ Set.range f then y (Classical.choose h) else default
  have ht (i : Fin M) : t (f i) = y i := by
    have hr : f i ∈ Set.range f := ⟨i, rfl⟩
    dsimp only [t]
    rw [dif_pos hr]
    exact congrArg y (f.injective (Classical.choose_spec hr))
  refine ⟨t, ht, ?_⟩
  ext x
  constructor
  · intro h j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    rw [ht]
    exact congrFun h i
  · intro h
    funext i
    exact (h (f i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).trans (ht i)

private theorem mpr_restrict_atom_mass {M N : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : Fin M ↪ Fin N) (P : PMF (Fin N → X)) (y : Fin M → X) :
    ((P.map (fun x => x ∘ f)) y).toReal = P.toMeasure.real {x | x ∘ f = y} := by
  have hf : Measurable (fun x : Fin N → X => x ∘ f) :=
    Measurable.of_eval (fun i => measurable_pi_apply (f i))
  rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y), measureReal_def,
    PMF.toMeasure_map_apply _ _ _ hf (MeasurableSet.singleton y)]
  rfl

/-- Restricting the actual access marks preserves the independent Bernoulli law. -/
theorem mpr_attempts_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    (mprAttemptsPMF p hp).map (fun x => x ∘ f) = mprAttemptsPMF (p ∘ f) (fun i => hp (f i)) := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  obtain ⟨t, ht, he⟩ := mpr_restrict_atom_pattern f y
  rw [mpr_restrict_atom_mass, he, mpr_attempts_pattern_mass, Finset.prod_map, mprAttemptsPMF_apply]
  have hnon : 0 ≤ ∏ i, mprAttemptWeight (p (f i)) (y i) :=
    Finset.prod_nonneg fun i _ => mprAttemptWeight_nonneg _ (hp (f i)) (y i)
  simp only [Function.comp_apply, ht, ENNReal.toReal_ofReal hnon]

/-- Restricting the actual batch arrivals keeps the corresponding coordinate laws. -/
theorem mpr_product_arrivals_restrict {M N : ℕ} (f : Fin M ↪ Fin N) (A : Fin N → PMF ℕ) :
    (mprProductArrivals A).map (fun x => x ∘ f) = mprProductArrivals (A ∘ f) := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  obtain ⟨t, ht, he⟩ := mpr_restrict_atom_pattern f y
  have hLeft : {x : Fin N → ℕ | ∀ j ∈ Finset.univ.map f, x j = t j} =
      {x | ∀ j ∈ Finset.univ.map f, x j ∈ ({t j} : Set ℕ)} := by
    ext x
    simp
  have hRight : ({y} : Set (Fin M → ℕ)) = {x | ∀ i ∈ Finset.univ, x i ∈ ({y i} : Set ℕ)} := by
    ext x
    simp [funext_iff]
  rw [mpr_restrict_atom_mass, he, hLeft, mpr_productArrivals_event_mass, Finset.prod_map,
    ← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y), ← measureReal_def, hRight,
    mpr_productArrivals_event_mass]
  simp [ht]

/-- The restricted slot kernel is the actual subnetwork kernel when received
subsets are autonomous and the two independent inputs project as prescribed. -/
theorem mpr_queue_kernel_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (C : MprChannel N) (J : MprChannel M)
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (A : PMF (Fin N → ℕ)) (a : PMF (Fin M → ℕ))
    (hA : A.map (fun x => x ∘ f) = a)
    (hB : (mprAttemptsPMF p hp).map (fun B => B ∘ f) = mprAttemptsPMF (p ∘ f) (fun i => hp (f i)))
    (hR : ∀ S, (mprReceptionPMF C S).map (mprRestrictPacketSet f) =
      mprReceptionPMF J (mprRestrictPacketSet f S)) (Q : Fin N → ℕ) :
    (mprQueueKernel C A p hp Q).map (fun x => x ∘ f) =
      mprQueueKernel J a (p ∘ f) (fun i => hp (f i)) (Q ∘ f) := by
  have hStep (R : Finset (Fin N)) :
      (A.map (queueStep Q R)).map (fun x => x ∘ f) =
        a.map (queueStep (Q ∘ f) (mprRestrictPacketSet f R)) := by
    rw [← hA, PMF.map_comp, PMF.map_comp]
    apply congrArg (A.map)
    funext x i
    simp [queueStep]
  calc
    _ = (mprAttemptsPMF p hp).bind (fun B =>
        ((mprReceptionPMF C (mprTransmitSet Q B)).map (mprRestrictPacketSet f)).bind
          (fun R => a.map (queueStep (Q ∘ f) R))) := by
      simp only [mprQueueKernel, PMF.map_bind, PMF.bind_map, hStep]
      rfl
    _ = _ := by
      rw [mprQueueKernel, ← hB, PMF.bind_map]
      simp only [hR, mpr_restrict_transmit_set]
      rfl

/-- Autonomous restriction with the actual independent access and arrival laws. -/
theorem mpr_queue_kernel_restrict_product {M N : ℕ} (f : Fin M ↪ Fin N)
    (C : MprChannel N) (J : MprChannel M) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (A : Fin N → PMF ℕ)
    (hR : ∀ S, (mprReceptionPMF C S).map (mprRestrictPacketSet f) =
      mprReceptionPMF J (mprRestrictPacketSet f S)) (Q : Fin N → ℕ) :
    (mprQueueKernel C (mprProductArrivals A) p hp Q).map (fun x => x ∘ f) =
      mprQueueKernel J (mprProductArrivals (A ∘ f)) (p ∘ f) (fun i => hp (f i)) (Q ∘ f) :=
  mpr_queue_kernel_restrict f C J p hp _ _ (mpr_product_arrivals_restrict f A)
    (mpr_attempts_restrict f p hp) hR Q

/-- Autonomous restriction commutes with the actual empty-start iterates. -/
theorem mpr_queue_iterate_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (C : MprChannel N) (J : MprChannel M)
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (A : PMF (Fin N → ℕ)) (a : PMF (Fin M → ℕ))
    (hK : ∀ Q, (mprQueueKernel C A p hp Q).map (fun x => x ∘ f) =
      mprQueueKernel J a (p ∘ f) (fun i => hp (f i)) (Q ∘ f))
    (n : ℕ) : (mprQueueIterate C A p hp n).map (fun x => x ∘ f) =
      mprQueueIterate J a (p ∘ f) (fun i => hp (f i)) n := by
  let P := mprQueueIterate C A p hp
  let Q := mprQueueIterate J a (p ∘ f) (fun i => hp (f i))
  let e (x : Fin N → ℕ) : Fin M → ℕ := x ∘ f
  have hIter (n : ℕ) : (P n).map e = Q n := by
    induction n with
    | zero =>
      change (PMF.pure (0 : Fin N → ℕ)).map e = PMF.pure (0 : Fin M → ℕ)
      rw [PMF.pure_map]
      rfl
    | succ n ih =>
      change ((P n).bind (mprQueueKernel C A p hp)).map e =
        (Q n).bind (mprQueueKernel J a (p ∘ f) (fun i => hp (f i)))
      rw [← ih, PMF.bind_map, PMF.map_bind]
      simp only [e, hK]
      rfl
  exact hIter n

/-- A proper empty-start limit projects to a proper limit for the isolated
subnetwork whenever the one-slot laws agree under coordinate restriction. -/
theorem mpr_stable_at_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (C : MprChannel N) (J : MprChannel M)
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (A : PMF (Fin N → ℕ)) (a : PMF (Fin M → ℕ))
    (hK : ∀ Q, (mprQueueKernel C A p hp Q).map (fun x => x ∘ f) =
      mprQueueKernel J a (p ∘ f) (fun i => hp (f i)) (Q ∘ f))
    (hStable : mprStableAt C A p hp) : mprStableAt J a (p ∘ f) (fun i => hp (f i)) := by
  let P := mprQueueIterate C A p hp
  let e (x : Fin N → ℕ) : Fin M → ℕ := x ∘ f
  obtain ⟨π, hπ⟩ := hStable
  exact ⟨π.map e, fun z => by
    simpa only [P, e, mpr_queue_iterate_restrict f C J p hp A a hK] using
      mpr_pmf_map_tendsto P π hπ e z⟩

/-- The autonomous coordinate projection preserves membership in the closed
union regions, including limits along changing access controls. -/
theorem mpr_union_region_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (C : MprChannel N) (J : MprChannel M)
    (A : (Fin N → ℝ) → PMF (Fin N → ℕ))
    (a : (Fin M → ℝ) → PMF (Fin M → ℕ))
    (hA : ∀ lam, (A lam).map (fun x => x ∘ f) = a (lam ∘ f))
    (hR : ∀ S, (mprReceptionPMF C S).map (mprRestrictPacketSet f) =
      mprReceptionPMF J (mprRestrictPacketSet f S)) :
    Set.MapsTo (fun lam : Fin N → ℝ => lam ∘ f) (mprUnionRegion C A) (mprUnionRegion J a) := by
  let e (lam : Fin N → ℝ) : Fin M → ℝ := lam ∘ f
  have he : Continuous e := continuous_pi (fun i => continuous_apply (f i))
  change mprUnionRegion C A ⊆ e ⁻¹' mprUnionRegion J a
  rw [mpr_unionRegion_eq_stableRates C A, mpr_unionRegion_eq_stableRates J a]
  apply closure_minimal _ (isClosed_closure.preimage he)
  intro lam hlam
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hlam
  obtain ⟨h₀, hp, hStable⟩ := hp
  apply subset_closure
  apply Set.mem_iUnion.mpr
  refine ⟨p ∘ f, (fun i => h₀ (f i)), fun i => hp (f i), ?_⟩
  exact mpr_stable_at_restrict f C J p hp (A lam) (a (e lam))
    (mpr_queue_kernel_restrict f C J p hp (A lam) (a (e lam)) (hA lam) (mpr_attempts_restrict f p hp) hR)
    hStable

/-- A subcritical scalar Geo/Geo queue converges to a proper PMF from empty. -/
theorem mpr_geo_iterate_subcritical_limit (lam srv : I) (h : (lam : ℝ) < srv) :
    ∃ π : PMF ℕ, ∀ x, Tendsto (fun n => (mprGeoIterate lam srv n x).toReal) atTop (𝓝 (π x).toReal) := by
  let D := mprIndependentPair (mprBernoulli srv) (mprBernoulli srv)
  have h₂ : D.map Prod.fst = mprBernoulli srv := mpr_independent_pair_fst _ _
  have h₃ : D.map Prod.snd = mprBernoulli srv := mpr_independent_pair_snd _ _
  obtain ⟨π, _, hlim⟩ := mpr_interferer_subcritical_limit lam lam srv srv D h₂ h₃ h h
  refine ⟨π.map Prod.fst, fun x => ?_⟩
  simpa only [mpr_interferer_iterate_fst lam lam srv D h₂] using
    mpr_pmf_map_tendsto (mprInterfererIterate lam lam D) π hlim Prod.fst x

/-- A persistently attempting coordinate with exogenous Bernoulli service
has tight queue lengths whenever its arrival rate is below that service. -/
theorem mpr_persistent_marked_coordinate_tail {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin N) → Finset (Fin N))
    (hSub : ∀ w S, decode w S ⊆ S) (i j : Fin N) (hij : i ≠ j) (eᵢ eⱼ : Ω → Bool)
    (hᵢ : ∀ w S, i ∈ decode w S ↔ i ∈ S ∧ eᵢ w = true)
    (hⱼ : ∀ w S, j ∈ decode w S ↔ j ∈ S ∧ eⱼ w = true)
    (lam : Fin N → I) (srv : I) (hE : P.map eᵢ = mprBernoulli srv) (hLoad : (lam i : ℝ) < srv)
    (δ : ℝ) (hδ : 0 < δ) : ∃ b : ℕ, ∀ᶠ n in atTop,
      (mprQueueIterate (mprChannelOfMarks P decode hSub)
        (mprProductArrivals (fun k => (mprBernoulli (lam k)).map Bool.toNat))
        (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) n).toMeasure.real {Q | b < Q i} ≤ δ := by
  let C := mprChannelOfMarks P decode hSub
  let A := mprProductArrivals (fun k => (mprBernoulli (lam k)).map Bool.toNat)
  let p : Fin N → ℝ := fun _ => 1
  let hp (k : Fin N) : p k ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let D := mprMarkInterfererLaw p hp P i j eᵢ eⱼ
  let ν := mprInterfererIterate (lam i) (lam j) D
  let W := mprQueueIterate C A p hp
  have hOne : mprBernoulli (1 : I) = PMF.pure true := by
    ext b
    cases b <;> norm_num [mpr_bernoulli_apply, PMF.pure_apply]
  have hF : D.map Prod.fst = mprBernoulli srv := by
    change (mprMarkInterfererLaw p hp P i j eᵢ eⱼ).map Prod.fst = _
    rw [mpr_mark_interferer_law p hp P i j hij eᵢ eⱼ]
    change (P.bind (fun w => (mprIndependentPair (mprBernoulli 1) (mprBernoulli 1)).map
      (fun u => (u.1 && eᵢ w, u.2 && eⱼ w)))).map Prod.fst = _
    have hPair : mprIndependentPair (PMF.pure true) (PMF.pure true) = PMF.pure (true,true) := by
      simp [mprIndependentPair, PMF.pure_map, PMF.pure_bind]
    simp only [hOne, hPair, PMF.pure_map, Bool.true_and, PMF.map_bind, Prod.fst]
    exact hE
  have hK (Q : Fin N → ℕ) :
      (mprQueueKernel C A p hp Q).map (mprQueuePair i j) =
        mprInterfererKernel (lam i) (lam j) D (mprQueuePair i j Q) :=
    mpr_marked_queue_kernel_pair P decode hSub i j eᵢ eⱼ hᵢ hⱼ A (lam i) (lam j)
      (mpr_bernoulli_product_arrivals_pair lam i j hij) p hp Q
  have hIter (n : ℕ) : (W n).map (mprQueuePair i j) = ν n :=
    mpr_queue_iterate_pair C A p hp i j _ ν hK rfl (fun _ => rfl) n
  have hProj (n : ℕ) : (W n).map (fun Q => Q i) = mprGeoIterate (lam i) srv n := by
    calc
      _ = ((W n).map (mprQueuePair i j)).map Prod.fst := by rw [PMF.map_comp] <;> rfl
      _ = _ := by rw [hIter]; exact mpr_interferer_iterate_fst (lam i) (lam j) srv D hF n
  obtain ⟨π, hπ⟩ := mpr_geo_iterate_subcritical_limit (lam i) srv hLoad
  obtain ⟨b, hb⟩ := mpr_pmf_nat_tail_of_pointwise (mprGeoIterate (lam i) srv) π hπ id δ hδ
  have hiMeas : Measurable (fun Q : Fin N → ℕ => Q i) := measurable_pi_apply i
  refine ⟨b, ?_⟩
  filter_upwards [hb] with n hn
  rw [← hProj n, ← PMF.toMeasure_map _ _ hiMeas, measureReal_def,
    Measure.map_apply hiMeas MeasurableSet.of_discrete] at hn
  exact hn

open Lean Elab Command in
run_cmd do
  for n in [``mpr_mem_restrict_packet_set, ``mpr_restrict_transmit_set,
      ``mpr_attempts_restrict, ``mpr_product_arrivals_restrict, ``mpr_queue_kernel_restrict,
      ``mpr_queue_kernel_restrict_product, ``mpr_queue_iterate_restrict, ``mpr_stable_at_restrict,
      ``mpr_union_region_restrict, ``mpr_geo_iterate_subcritical_limit,
      ``mpr_persistent_marked_coordinate_tail] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

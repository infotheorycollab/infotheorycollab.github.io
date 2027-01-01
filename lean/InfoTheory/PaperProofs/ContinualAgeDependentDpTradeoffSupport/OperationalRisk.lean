import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model

/-!
# From history-conditioned privacy to a private static release

Conditioning on a current population snapshot leaves the users' paths independent. Averaging
the protected user's transcript law over the other users' conditional path distribution and
keeping just the estimate gives an ordinary static private channel.
-/


open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

private noncomputable def endWeight {S : Type*} [Fintype S] [DecidableEq S]
    (mc : MarkovChain S) (k : ℕ) (b : S) (z : Fin (k + 1) → S) : ℝ :=
  if z (Fin.last k) = b then mc.trajProb k z / mc.π b else 0

private lemma endWeight_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (mc : MarkovChain S) (k : ℕ) (b : S) (z : Fin (k + 1) → S) :
    0 ≤ endWeight mc k b z := by
  unfold endWeight
  split_ifs
  · exact div_nonneg (mc.trajProb_nonneg k z) (mc.π_nonneg b)
  · exact le_rfl

private lemma sum_endWeight {S : Type*} [Fintype S] [DecidableEq S]
    (mc : MarkovChain S) (k : ℕ) (b : S) :
    ∑ z, endWeight mc k b z = 1 := by
  calc
    ∑ z, endWeight mc k b z =
      (∑ z : Fin (k + 1) → S, if z (Fin.last k) = b then mc.trajProb k z else 0) /
        mc.π b := by
      rw [Finset.sum_div]
      simp [endWeight, ite_div]
    _ = 1 := by rw [mc.sum_trajProb_last, div_self (mc.π_pos b).ne']

private lemma sum_product_endWeight {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (mc : MarkovChain S) (k : ℕ) (x : I → S) :
    ∑ Z : I → Fin (k + 1) → S, ∏ i, endWeight mc k (x i) (Z i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [sum_endWeight]

private lemma sum_product_split {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (i : I) (w : I → A → ℝ) (g : (I → A) → ℝ) :
    ∑ X : I → A, (∏ j, w j (X j)) * g X =
      ∑ Z : {j // j ≠ i} → A, (∏ j : {j // j ≠ i}, w j (Z j)) *
        (∑ z : A, w i z * g ((Equiv.funSplitAt i A).symm (z, Z))) := by
  classical
  let e := Equiv.funSplitAt i A
  rw [Fintype.sum_equiv e _ (fun p =>
    (∏ j : {j // j ≠ i}, w j (p.2 j)) * (w i p.1 * g (e.symm p))) ?_]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    rfl
  · intro X
    rw [Equiv.symm_apply_apply]
    change (∏ j, w j (X j)) * g X = (∏ j : {j // j ≠ i}, w j (X j)) * (w i (X i) * g X)
    rw [← mul_assoc]
    congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase i) (by simp) _

section Snapshot

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] {m T : ℕ}

/-- The usual one-coordinate privacy condition for a kernel on a single population snapshot. -/
def StaticDP (K : Kernel (Fin m → S) ℝ) (ε δ : ℝ) : Prop :=
  ∀ (i : Fin m) (x : Fin m → S) (b b' : S) (B : Set ℝ), MeasurableSet B →
    (K (Function.update x i b) B).toReal ≤
      Real.exp ε * (K (Function.update x i b') B).toReal + δ

/-- Law of the current estimate given the current population snapshot. Its weights are the
independent conditional path probabilities of all users. -/
noncomputable def snapshotLaw (mc : MarkovChain S) (M : CausalMechanism S m T)
    (t : Fin T) (x : Fin m → S) : Measure ℝ :=
  ∑ X : Fin m → Fin (t.1 + 2) → S,
    ENNReal.ofReal (∏ j, endWeight mc (t.1 + 1) (x j) (X j)) •
      ((M.prefixKernel (t.1 + 1) t.2 X).map (fun Y => Y (Fin.last t.1)))

instance snapshotLaw_isProbabilityMeasure (mc : MarkovChain S) (M : CausalMechanism S m T)
    (t : Fin T) (x : Fin m → S) : IsProbabilityMeasure (snapshotLaw mc M t x) := by
  refine ⟨?_⟩
  unfold snapshotLaw
  rw [CausalMechanism.measure_finset_sum_apply]
  have heval : Measurable (fun Y : Fin (t.1 + 1) → ℝ => Y (Fin.last t.1)) :=
    measurable_pi_apply _
  simp_rw [smul_apply, Measure.map_apply heval MeasurableSet.univ,
    Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg, sum_product_endWeight, ENNReal.ofReal_one]
  exact fun X _ => Finset.prod_nonneg fun j _ => endWeight_nonneg mc _ (x j) (X j)

/-- The ordinary static kernel obtained by retaining the final estimate. -/
noncomputable def snapshotKernel (mc : MarkovChain S) (M : CausalMechanism S m T) (t : Fin T) :
    Kernel (Fin m → S) ℝ :=
  Kernel.ofFunOfCountable (snapshotLaw mc M t)

instance snapshotKernel_isMarkovKernel (mc : MarkovChain S) (M : CausalMechanism S m T)
    (t : Fin T) : IsMarkovKernel (snapshotKernel mc M t) :=
  ⟨snapshotLaw_isProbabilityMeasure mc M t⟩

omit [DiscreteMeasurableSpace S] in
private lemma condLaw_apply_toReal (mc : MarkovChain S) (M : CausalMechanism S m T)
    (t : Fin T) (i : Fin m) (h : Fin m → Fin (t.1 + 2) → S) (b : S)
    (A : Set (Fin (t.1 + 1) → ℝ)) :
    (M.condLaw mc t i h b A).toReal =
      ∑ z : Fin (t.1 + 2) → S, endWeight mc (t.1 + 1) b z *
        (M.prefixKernel (t.1 + 1) t.2 (updateUser i z h) A).toReal := by
  have hterm : ∀ z : Fin (t.1 + 2) → S,
      (if z (Fin.last (t.1 + 1)) = b then
        ENNReal.ofReal (mc.trajProb (t.1 + 1) z / mc.π b) •
          M.prefixKernel (t.1 + 1) t.2 (updateUser i z h) else 0) A =
      ENNReal.ofReal (endWeight mc (t.1 + 1) b z) *
        M.prefixKernel (t.1 + 1) t.2 (updateUser i z h) A := by
    intro z
    simp only [endWeight]
    split_ifs <;> simp [smul_eq_mul]
  rw [CausalMechanism.condLaw, CausalMechanism.measure_finset_sum_apply]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (endWeight_nonneg mc _ b _)]

omit [DiscreteMeasurableSpace S] in
private lemma snapshotLaw_apply_toReal (mc : MarkovChain S) (M : CausalMechanism S m T)
    (t : Fin T) (x : Fin m → S) (B : Set ℝ) (hB : MeasurableSet B) :
    (snapshotLaw mc M t x B).toReal =
      ∑ X : Fin m → Fin (t.1 + 2) → S,
        (∏ j, endWeight mc (t.1 + 1) (x j) (X j)) *
          (M.prefixKernel (t.1 + 1) t.2 X ((fun Y => Y (Fin.last t.1)) ⁻¹' B)).toReal := by
  have heval : Measurable (fun Y : Fin (t.1 + 1) → ℝ => Y (Fin.last t.1)) :=
    measurable_pi_apply _
  rw [snapshotLaw, CausalMechanism.measure_finset_sum_apply]
  simp_rw [smul_apply, Measure.map_apply heval hB, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ =>
    endWeight_nonneg mc _ (x j) (X j))]

/-- History-conditioned ADP implies ordinary static DP for the current-release conditional law. -/
theorem snapshotKernel_staticDP (mc : MarkovChain S) (M : CausalMechanism S m T) {ε δ : ℝ}
    (hADP : SatisfiesADP mc M ε δ) (t : Fin T) : StaticDP (snapshotKernel mc M t) ε δ := by
  classical
  intro i x b b' B hB
  let A : Set (Fin (t.1 + 1) → ℝ) := (fun Y => Y (Fin.last t.1)) ⁻¹' B
  have hA : MeasurableSet A := (measurable_pi_apply _) hB
  let e := Equiv.funSplitAt i (Fin (t.1 + 2) → S)
  let w (Z : {j : Fin m // j ≠ i} → Fin (t.1 + 2) → S) :=
    ∏ j : {j : Fin m // j ≠ i}, endWeight mc (t.1 + 1) (x j) (Z j)
  let h (Z : {j : Fin m // j ≠ i} → Fin (t.1 + 2) → S) :=
    e.symm (fun _ => b, Z)
  have hsplit (c : S) : (snapshotLaw mc M t (Function.update x i c) B).toReal =
      ∑ Z, w Z * (M.condLaw mc t i (h Z) c A).toReal := by
    rw [snapshotLaw_apply_toReal _ _ _ _ _ hB, sum_product_split i]
    refine Finset.sum_congr rfl fun Z _ => ?_
    have hw : (∏ j : {j : Fin m // j ≠ i},
        endWeight mc (t.1 + 1) (Function.update x i c j) (Z j)) = w Z := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Function.update_of_ne j.property]
    rw [hw, condLaw_apply_toReal]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Function.update_self]
    have hreplace : e.symm (z, Z) = updateUser i z (h Z) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [e, h, updateUser, Equiv.funSplitAt_symm_apply]
      · simp [e, h, updateUser, hj, Equiv.funSplitAt_symm_apply]
    rw [hreplace]
  change (snapshotLaw mc M t (Function.update x i b) B).toReal ≤
    Real.exp ε * (snapshotLaw mc M t (Function.update x i b') B).toReal + δ
  rw [hsplit b, hsplit b']
  have hsum : ∑ Z, w Z = 1 :=
    sum_product_endWeight mc (t.1 + 1) (fun j : {j : Fin m // j ≠ i} => x j)
  calc
    ∑ Z, w Z * (M.condLaw mc t i (h Z) b A).toReal ≤
        ∑ Z, w Z * (Real.exp ε * (M.condLaw mc t i (h Z) b' A).toReal + δ) := by
      refine Finset.sum_le_sum fun Z _ => ?_
      have hw : 0 ≤ w Z := Finset.prod_nonneg fun j _ => endWeight_nonneg mc _ (x j) (Z j)
      by_cases hw0 : w Z = 0
      · simp [hw0]
      · refine mul_le_mul_of_nonneg_left (hADP t i (h Z) ?_ b b' A hA) hw
        intro j hj
        have hz : endWeight mc (t.1 + 1) (x j) (Z ⟨j, hj⟩) ≠ 0 :=
          fun hz => hw0 (Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) hz)
        have hhj : h Z j = Z ⟨j, hj⟩ := by
          simp [h, e, Equiv.funSplitAt_symm_apply, hj]
        rw [hhj]
        unfold endWeight at hz
        split_ifs at hz with hend
        · exact lt_of_le_of_ne (mc.trajProb_nonneg _ _) (fun h0 => hz (by rw [← h0, zero_div]))
        · exact (hz rfl).elim
    _ = Real.exp ε * (∑ Z, w Z * (M.condLaw mc t i (h Z) b' A).toReal) + δ := by
      simp_rw [mul_add, mul_left_comm (w _) (Real.exp ε), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]


/-- Static Bayes risk for a one-release kernel under the product stationary prior. -/
noncomputable def staticRisk (mc : MarkovChain S) (f : S → ℝ) (K : Kernel (Fin m → S) ℝ) :
    ℝ≥0∞ :=
  ∑ x : Fin m → S, ENNReal.ofReal (∏ i, mc.π (x i)) *
    ∫⁻ y, ENNReal.ofReal ((y - ∑ i, f (x i)) ^ 2) ∂(K x)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma snapshotWeight_mul (mc : MarkovChain S) (k : ℕ)
    (X : Fin m → Fin (k + 1) → S) (x : Fin m → S) :
    ENNReal.ofReal (∏ j, mc.π (x j)) *
        ENNReal.ofReal (∏ j, endWeight mc k (x j) (X j)) =
      if (fun j => X j (Fin.last k)) = x then ENNReal.ofReal (mc.popTrajProb m k X) else 0 := by
  classical
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => mc.π_nonneg (x j)),
    ← Finset.prod_mul_distrib]
  simp_rw [endWeight, mul_ite, mul_zero, mul_div_cancel₀ _ (mc.π_pos _).ne']
  rw [Fintype.prod_ite_zero]
  by_cases hx : (fun j => X j (Fin.last k)) = x
  · have hpoint j : X j (Fin.last k) = x j := congrFun hx j
    simp [hpoint, MarkovChain.popTrajProb]
  · have hpoint : ¬ ∀ j, X j (Fin.last k) = x j := fun h => hx (funext h)
    simp [hx, hpoint]

/-- Snapshot averaging preserves the loss of the current estimate on its prefix. -/
theorem staticRisk_snapshotKernel (mc : MarkovChain S) (f : S → ℝ) (M : CausalMechanism S m T)
    (t : Fin T) :
    staticRisk mc f (snapshotKernel mc M t) =
      ∑ X : Fin m → Fin (t.1 + 2) → S, ENNReal.ofReal (mc.popTrajProb m (t.1 + 1) X) *
        ∫⁻ Y, ENNReal.ofReal ((Y (Fin.last t.1) - popQuery f X (Fin.last (t.1 + 1))) ^ 2)
          ∂(M.prefixKernel (t.1 + 1) t.2 X) := by
  classical
  have heval : Measurable (fun Y : Fin (t.1 + 1) → ℝ => Y (Fin.last t.1)) :=
    measurable_pi_apply _
  change (∑ x, ENNReal.ofReal (∏ i, mc.π (x i)) *
    ∫⁻ y, ENNReal.ofReal ((y - ∑ i, f (x i)) ^ 2) ∂(snapshotLaw mc M t x)) = _
  simp only [snapshotLaw, lintegral_finsetSum_measure, lintegral_smul_measure,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp_rw [← mul_assoc, snapshotWeight_mul]
  rw [Finset.sum_eq_single (fun j => X j (Fin.last (t.1 + 1)))]
  · simp only [ite_true]
    congr 1
    rw [lintegral_map _ heval]
    · rfl
    · fun_prop
  · intro x _ hx
    simp [Ne.symm hx]
  · simp


omit [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S] in
private lemma prefixKernel_map_init (M : CausalMechanism S m T) {k : ℕ} (hk : k + 1 ≤ T)
    (X : Fin m → Fin (k + 2) → S) :
    (M.prefixKernel (k + 1) hk X).map Fin.init =
      M.prefixKernel k (Nat.le_of_succ_le hk) (restrictTraj k (Nat.le_succ k) X) := by
  have hini : Measurable (@Fin.init k (fun _ => ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.castSucc
  ext A hA
  rw [Measure.map_apply hini hA]
  simp only [CausalMechanism.prefixKernel]
  rw [Kernel.map_apply' _ CausalMechanism.measurable_snocReal _ (hini hA)]
  have hpre : CausalMechanism.snocReal ⁻¹' (Fin.init ⁻¹' A) = Prod.fst ⁻¹' A := by
    ext p
    simp [CausalMechanism.snocReal, Fin.init_snoc]
  have := M.isMarkov ⟨k, hk⟩
  rw [hpre, Kernel.compProd_preimage_fst hA, Kernel.comap_apply]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma sum_trajectory_remove_last (mc : MarkovChain S) (k : ℕ)
    (F : (Fin m → Fin (k + 1) → S) → ℝ≥0∞) :
    ∑ X : Fin m → Fin (k + 2) → S,
      ENNReal.ofReal (mc.popTrajProb m (k + 1) X) * F (restrictTraj k (Nat.le_succ k) X) =
    ∑ X : Fin m → Fin (k + 1) → S, ENNReal.ofReal (mc.popTrajProb m k X) * F X := by
  let e : (Fin m → Fin (k + 2) → S) ≃ (Fin m → Fin (k + 1) → S) × (Fin m → S) :=
    { toFun := fun X => (fun j => Fin.init (X j), fun j => X j (Fin.last (k + 1)))
      invFun := fun p j => Fin.snoc (p.1 j) (p.2 j)
      left_inv := by intro X; funext j; exact Fin.snoc_init_self (X j)
      right_inv := by intro p; ext j <;> simp }
  let trans (X : Fin m → Fin (k + 1) → S) (z : Fin m → S) :=
    ∏ j, mc.P (X j (Fin.last k)) (z j)
  rw [Fintype.sum_equiv e _ (fun p => ENNReal.ofReal (trans p.1 p.2) *
    (ENNReal.ofReal (mc.popTrajProb m k p.1) * F p.1)) ?_]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun X _ => ?_
    change (∑ z, ENNReal.ofReal (trans X z) * (ENNReal.ofReal (mc.popTrajProb m k X) * F X)) = _
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg]
    · have htrans : ∑ z, trans X z = 1 := by
        dsimp [trans]
        rw [← Fintype.prod_sum]
        simp [mc.P_sum_one]
      simp [htrans]
    · exact fun z _ => Finset.prod_nonneg fun j _ => mc.P_nonneg _ _
  · intro X
    have hprob : mc.popTrajProb m (k + 1) X = trans (e X).1 (e X).2 * mc.popTrajProb m k (e X).1 := by
      simp only [trans, MarkovChain.popTrajProb, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [MarkovChain.trajProb, Fin.prod_univ_castSucc]
      change mc.π (X j 0) * _ = mc.P (X j (Fin.last k).castSucc) (X j (Fin.last (k + 1))) *
        (mc.π (X j 0) * _)
      simp only [Fin.succ_last, e, Equiv.coe_fn_mk, Fin.init]
      have hprod :
          (∏ i : Fin k, mc.P (X j i.castSucc.castSucc) (X j i.castSucc.succ)) =
            ∏ i : Fin k, mc.P (X j i.castSucc.castSucc) (X j i.succ.castSucc) := rfl
      rw [hprod]
      ring
    rw [hprob, ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => mc.P_nonneg _ _), mul_assoc]
    rfl

private noncomputable def prefixRiskAt (mc : MarkovChain S) (f : S → ℝ)
    (M : CausalMechanism S m T) (k : ℕ) (hk : k ≤ T) (j : ℕ) (hj : j < k) : ℝ≥0∞ :=
  ∑ X : Fin m → Fin (k + 1) → S, ENNReal.ofReal (mc.popTrajProb m k X) *
    ∫⁻ Y, ENNReal.ofReal ((Y ⟨j, hj⟩ - popQuery f X (Fin.succ ⟨j, hj⟩)) ^ 2)
      ∂(M.prefixKernel k hk X)

omit [DiscreteMeasurableSpace S] in
private lemma prefixRiskAt_succ (mc : MarkovChain S) (f : S → ℝ)
    (M : CausalMechanism S m T) {k j : ℕ} (hk : k + 1 ≤ T) (hj : j < k) :
    prefixRiskAt mc f M (k + 1) hk j (Nat.lt_succ_of_lt hj) =
      prefixRiskAt mc f M k (Nat.le_of_succ_le hk) j hj := by
  unfold prefixRiskAt
  rw [← sum_trajectory_remove_last mc k (fun X =>
    ∫⁻ Y, ENNReal.ofReal ((Y ⟨j, hj⟩ - popQuery f X (Fin.succ ⟨j, hj⟩)) ^ 2)
      ∂(M.prefixKernel k (Nat.le_of_succ_le hk) X))]
  refine Finset.sum_congr rfl fun X _ => ?_
  congr 1
  rw [← prefixKernel_map_init M hk X, lintegral_map]
  · rfl
  · fun_prop
  · exact Measurable.of_eval fun i => measurable_pi_apply i.castSucc

/-- Later data and releases do not affect the mean squared error of the current estimate. -/
theorem staticRisk_snapshotKernel_eq_stepMSE (mc : MarkovChain S) (f : S → ℝ)
    (M : CausalMechanism S m T) (t : Fin T) :
    staticRisk mc f (snapshotKernel mc M t) = stepMSE mc f M t := by
  rw [staticRisk_snapshotKernel]
  change prefixRiskAt mc f M (t.1 + 1) t.2 t.1 (Nat.lt_succ_self _) =
    prefixRiskAt mc f M T le_rfl t.1 t.2
  have hmain : ∀ d : ℕ, ∀ hd : t.1 + 1 + d ≤ T,
      prefixRiskAt mc f M (t.1 + 1) t.2 t.1 (Nat.lt_succ_self _) =
        prefixRiskAt mc f M (t.1 + 1 + d) hd t.1 (by omega) := by
    intro d
    induction d with
    | zero => intro hd; rfl
    | succ d ih =>
      intro hd
      exact (ih (Nat.le_of_succ_le hd)).trans (prefixRiskAt_succ mc f M hd
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))).symm
  simpa only [Nat.add_sub_of_le t.2] using hmain (T - (t.1 + 1)) (by omega)

/-- The optimal risk under the conventional single-snapshot privacy constraint. -/
noncomputable def staticInfRisk (mc : MarkovChain S) (f : S → ℝ) (m : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (K : Kernel (Fin m → S) ℝ) (_ : IsMarkovKernel K) (_ : StaticDP K ε δ), staticRisk mc f K

/-- A feasible continual mechanism has at least the one-release Bayes risk at every time. -/
theorem staticInfRisk_le_stepMSE (mc : MarkovChain S) (f : S → ℝ) (M : CausalMechanism S m T)
    {ε δ : ℝ} (hM : SatisfiesADP mc M ε δ) (t : Fin T) :
    staticInfRisk mc f m ε δ ≤ stepMSE mc f M t := by
  rw [← staticRisk_snapshotKernel_eq_stepMSE]
  unfold staticInfRisk
  exact iInf_le_of_le (snapshotKernel mc M t)
    (iInf_le_of_le (snapshotKernel_isMarkovKernel mc M t)
      (iInf_le _ (snapshotKernel_staticDP mc M hM t)))

theorem staticInfRisk_le_horizonInfRisk (mc : MarkovChain S) (f : S → ℝ)
    (m n : ℕ) (ε δ : ℝ) (C : CausalMechanism S m (n + 1) → Prop) :
    staticInfRisk mc f m ε δ ≤ horizonInfRisk mc f m (n + 1) ε δ C := by
  unfold horizonInfRisk
  refine le_iInf fun M => le_iInf fun hM => le_iInf fun _ => ?_
  unfold avgRiskENNReal
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  calc
    staticInfRisk mc f m ε δ * (↑(n + 1) : ℝ≥0∞) =
        ∑ t : Fin (n + 1), staticInfRisk mc f m ε δ := by simp [mul_comm]
    _ ≤ ∑ t : Fin (n + 1), stepMSE mc f M t :=
      Finset.sum_le_sum fun t _ => staticInfRisk_le_stepMSE mc f M hM t

private noncomputable def liftStatic (K : Kernel (Fin m → S) ℝ) [IsMarkovKernel K] :
    CausalMechanism S m 1 where
  K t := K.comap (fun p i => p.1 i (Fin.last (t.1 + 1))) (by
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))
  isMarkov _ := inferInstance

omit [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S] in
private lemma liftStatic_prefix (K : Kernel (Fin m → S) ℝ) [IsMarkovKernel K]
    (X : Fin m → Fin 2 → S) :
    (liftStatic K).prefixKernel 1 le_rfl X =
      (K (fun i => X i (Fin.last 1))).map (fun r : ℝ => CausalMechanism.snocReal ((Fin.elim0 : Fin 0 → ℝ), r)) := by
  have hemb : Measurable (fun r : ℝ => CausalMechanism.snocReal ((Fin.elim0 : Fin 0 → ℝ), r)) :=
    CausalMechanism.measurable_snocReal.comp (measurable_const.prodMk measurable_id)
  ext A hA
  have : IsMarkovKernel ((liftStatic K).K ⟨0, Nat.zero_lt_succ 0⟩) :=
    (liftStatic K).isMarkov _
  simp only [CausalMechanism.prefixKernel]
  rw [Kernel.map_apply' _ CausalMechanism.measurable_snocReal _ hA,
    Kernel.compProd_apply (CausalMechanism.measurable_snocReal hA),
    Kernel.comap_apply, Kernel.deterministic_apply, lintegral_dirac]
  rw [Measure.map_apply hemb hA]
  rfl

private lemma liftStatic_satisfiesADP (mc : MarkovChain S)
    (K : Kernel (Fin m → S) ℝ) [IsMarkovKernel K] {ε δ : ℝ} (hK : StaticDP K ε δ) :
    SatisfiesADP mc (liftStatic K) ε δ := by
  intro t
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  intro i h _ b b' B hB
  let emb (r : ℝ) := CausalMechanism.snocReal ((Fin.elim0 : Fin 0 → ℝ), r)
  have hemb : Measurable emb :=
    CausalMechanism.measurable_snocReal.comp (measurable_const.prodMk measurable_id)
  have hcond (b : S) : ((liftStatic K).condLaw mc 0 i h b) B =
      K (Function.update (fun j => h j (Fin.last 1)) i b) (emb ⁻¹' B) := by
    rw [CausalMechanism.condLaw, CausalMechanism.measure_finset_sum_apply]
    have hterm (z : Fin 2 → S) :
        (if z (Fin.last 1) = b then ENNReal.ofReal (mc.trajProb 1 z / mc.π b) •
          (liftStatic K).prefixKernel 1 le_rfl (updateUser i z h) else 0) B =
        ENNReal.ofReal (endWeight mc 1 b z) *
          K (Function.update (fun j => h j (Fin.last 1)) i b) (emb ⁻¹' B) := by
      simp only [endWeight]
      split_ifs with hz
      · rw [smul_apply, liftStatic_prefix, Measure.map_apply hemb hB, smul_eq_mul]
        have hdata : (fun j => updateUser i z h j (Fin.last 1)) =
            Function.update (fun j => h j (Fin.last 1)) i b := by
          funext j
          by_cases hj : j = i
          · subst j; simpa [updateUser] using hz
          · simp [updateUser, hj]
        rw [hdata]
      · simp
    change (∑ z : Fin 2 → S, (if z (Fin.last 1) = b then
      ENNReal.ofReal (mc.trajProb 1 z / mc.π b) •
        (liftStatic K).prefixKernel 1 le_rfl (updateUser i z h) else 0) B) = _
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun z _ => endWeight_nonneg mc 1 b z),
      sum_endWeight, ENNReal.ofReal_one, one_mul]
  rw [hcond b, hcond b']
  exact hK i _ b b' _ (hemb hB)

private lemma liftStatic_avgRisk (mc : MarkovChain S) (f : S → ℝ) (K : Kernel (Fin m → S) ℝ)
    [IsMarkovKernel K] :
    avgRiskENNReal mc f (liftStatic K) = staticRisk mc f K := by
  have hemb : Measurable (fun r : ℝ => CausalMechanism.snocReal ((Fin.elim0 : Fin 0 → ℝ), r)) :=
    CausalMechanism.measurable_snocReal.comp (measurable_const.prodMk measurable_id)
  have heval : Measurable (fun Y : Fin 1 → ℝ => Y 0) := measurable_pi_apply 0
  have hlaw (x : Fin m → S) : snapshotLaw mc (liftStatic K) 0 x = K x := by
    unfold snapshotLaw
    change (∑ X : Fin m → Fin 2 → S,
      ENNReal.ofReal (∏ j, endWeight mc 1 (x j) (X j)) •
        ((liftStatic K).prefixKernel 1 le_rfl X).map (fun Y : Fin 1 → ℝ => Y 0)) = K x
    simp_rw [liftStatic_prefix, Measure.map_map heval hemb]
    have hcomp : (fun Y : Fin 1 → ℝ => Y 0) ∘
        (fun r : ℝ => CausalMechanism.snocReal ((Fin.elim0 : Fin 0 → ℝ), r)) = id := by
      funext r
      rfl
    rw [hcomp]
    simp only [Measure.map_id]
    have hterm (X : Fin m → Fin 2 → S) :
        ENNReal.ofReal (∏ j, endWeight mc 1 (x j) (X j)) • K (fun j => X j (Fin.last 1)) =
          ENNReal.ofReal (∏ j, endWeight mc 1 (x j) (X j)) • K x := by
      by_cases hx : (fun j => X j (Fin.last 1)) = x
      · rw [hx]
      · have hnot : ¬ ∀ j, X j (Fin.last 1) = x j := fun h => hx (funext h)
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        have hz : (∏ j, endWeight mc 1 (x j) (X j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by unfold endWeight; rw [ite_eq_right hj])
        simp [hz]
    simp_rw [hterm]
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg, sum_product_endWeight,
      ENNReal.ofReal_one, one_smul]
    exact fun X _ => Finset.prod_nonneg fun j _ => endWeight_nonneg mc 1 (x j) (X j)
  rw [avgRiskENNReal, Fin.sum_univ_one, Nat.cast_one, div_one,
    ← staticRisk_snapshotKernel_eq_stepMSE]
  simp only [staticRisk, snapshotKernel]
  change (∑ x : Fin m → S, ENNReal.ofReal (∏ j, mc.π (x j)) *
    ∫⁻ y, ENNReal.ofReal ((y - ∑ i, f (x i)) ^ 2) ∂(snapshotLaw mc (liftStatic K) 0 x)) = _
  simp_rw [hlaw]

/-- A one-step horizon has exactly the ordinary static optimum for the same product prior. -/
theorem horizonInfRisk_one_eq_staticInfRisk (mc : MarkovChain S) (f : S → ℝ)
    (m : ℕ) (ε δ : ℝ) :
    horizonInfRisk mc f m 1 ε δ (fun _ => True) = staticInfRisk mc f m ε δ := by
  apply le_antisymm _ (staticInfRisk_le_horizonInfRisk mc f m 0 ε δ _)
  unfold staticInfRisk
  refine le_iInf fun K => le_iInf fun hK => le_iInf fun hDP => ?_
  rw [← liftStatic_avgRisk mc f K]
  unfold horizonInfRisk
  exact iInf_le_of_le (liftStatic K)
    (iInf_le_of_le (liftStatic_satisfiesADP mc K hDP) (iInf_le _ trivial))

end Snapshot

private lemma zeroMechanism_prefix {m T : ℕ} (k : ℕ) (hk : k ≤ T)
    (X : Fin m → Fin (k + 1) → Bool) :
    (zeroMechanism Bool m T).prefixKernel k hk X = Measure.dirac (fun _ => 0) := by
  induction k with
  | zero =>
    simp only [CausalMechanism.prefixKernel, Kernel.deterministic_apply]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    ext A hA
    have := (zeroMechanism Bool m T).prefixKernel_isMarkov k (Nat.le_of_succ_le hk)
    rw [CausalMechanism.prefixKernel, Kernel.map_apply' _
      CausalMechanism.measurable_snocReal _ hA]
    change (_ ⊗ₖ Kernel.deterministic (fun _ => (0 : ℝ)) measurable_const) X
      (CausalMechanism.snocReal ⁻¹' A) = _
    rw [Kernel.compProd_deterministic_apply measurable_const
      (CausalMechanism.measurable_snocReal hA), Kernel.comap_apply, ih]
    have hset :
        {b : Fin k → ℝ | (b, (0 : ℝ)) ∈ CausalMechanism.snocReal ⁻¹' A} =
          (fun b => CausalMechanism.snocReal (b, 0)) ⁻¹' A := rfl
    have hmeas : Measurable (fun b : Fin k → ℝ => CausalMechanism.snocReal (b, 0)) :=
      CausalMechanism.measurable_snocReal.comp (measurable_id.prodMk measurable_const)
    rw [hset, Measure.dirac_apply' _ (hmeas hA), Measure.dirac_apply' _ hA]
    have hsnoc : CausalMechanism.snocReal ((fun _ : Fin k => (0 : ℝ)), 0) =
        fun _ => 0 := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact Fin.snoc_last _ _
      · exact Fin.snoc_castSucc _ _ _
    classical
    simp only [Set.indicator_apply, Set.mem_preimage, hsnoc]
    split <;> rfl

private lemma zeroMechanism_isSymmetricFreshOrHold (m T : ℕ) :
    IsSymmetricFreshOrHold (zeroMechanism Bool m T) := by
  intro t
  refine ⟨fun _ => false, Kernel.deterministic (fun _ => 0) measurable_const,
    Kernel.deterministic (fun _ => 0) measurable_const, measurable_const, inferInstance,
    inferInstance, fun X y => ?_⟩
  simp [zeroMechanism, Kernel.deterministic_apply]

private lemma horizonInfRisk_le_square_users (mc : MarkovChain Bool) (m n : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (C : CausalMechanism Bool m (n + 1) → Prop)
    (hC : C (zeroMechanism Bool m (n + 1))) :
    horizonInfRisk mc boolToReal m (n + 1) ε δ C ≤ ENNReal.ofReal ((m : ℝ) ^ 2) := by
  calc
    horizonInfRisk mc boolToReal m (n + 1) ε δ C ≤
        avgRiskENNReal mc boolToReal (zeroMechanism Bool m (n + 1)) :=
      iInf_le_of_le _ (iInf_le_of_le (zeroMechanism_satisfiesADP mc m (n + 1) hε hδ) (iInf_le _ hC))
    _ ≤ ENNReal.ofReal ((m : ℝ) ^ 2) := by
      unfold avgRiskENNReal
      rw [ENNReal.div_le_iff_le_mul (by simp) (by simp)]
      calc
        ∑ t : Fin (n + 1), stepMSE mc boolToReal (zeroMechanism Bool m (n + 1)) t ≤
            ∑ _t : Fin (n + 1), ENNReal.ofReal ((m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun t _ => ?_
          unfold stepMSE CausalMechanism.transcriptKernel
          simp_rw [zeroMechanism_prefix]
          calc
            _ ≤ ∑ X : Fin m → Fin (n + 2) → Bool,
              ENNReal.ofReal (mc.popTrajProb m (n + 1) X) * ENNReal.ofReal ((m : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (zero_le)
              rw [lintegral_dirac]
              apply ENNReal.ofReal_le_ofReal
              have hq0 : 0 ≤ popQuery boolToReal X t.succ :=
                Finset.sum_nonneg fun i _ => by cases X i t.succ <;> simp [boolToReal]
              have hqm : popQuery boolToReal X t.succ ≤ (m : ℝ) := by
                calc
                  popQuery boolToReal X t.succ ≤ ∑ _j : Fin m, (1 : ℝ) :=
                    Finset.sum_le_sum fun j _ => by cases X j t.succ <;> simp [boolToReal]
                  _ = m := by simp
              nlinarith
            _ = ENNReal.ofReal ((m : ℝ) ^ 2) := by
              rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg, mc.sum_popTrajProb_eq_one,
                ENNReal.ofReal_one, one_mul]
              exact fun X _ => mc.popTrajProb_nonneg m (n + 1) X
        _ = ENNReal.ofReal ((m : ℝ) ^ 2) * (↑(n + 1) : ℝ≥0∞) := by simp [mul_comm]

theorem staticInfRisk_binary_ne_top (mc : MarkovChain Bool) (m : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : staticInfRisk mc boolToReal m ε δ ≠ ⊤ := by
  rw [← horizonInfRisk_one_eq_staticInfRisk]
  exact ((horizonInfRisk_le_square_users mc m 0 hε hδ _ trivial).trans_lt ENNReal.ofReal_lt_top).ne

private lemma horizonInfRisk_mono_class {m T : ℕ} (mc : MarkovChain Bool) {ε δ : ℝ}
    (C₁ C₂ : CausalMechanism Bool m T → Prop) (hC : ∀ M, C₂ M → C₁ M) :
    horizonInfRisk mc boolToReal m T ε δ C₁ ≤ horizonInfRisk mc boolToReal m T ε δ C₂ := by
  unfold horizonInfRisk
  refine le_iInf fun M => le_iInf fun hM => le_iInf fun hCM => ?_
  exact iInf_le_of_le M (iInf_le_of_le hM (iInf_le _ (hC M hCM)))

/-- The static lower bound and risk ordering for the nested mechanism classes. -/
theorem continual_risk_chain (m : ℕ) {ε δ γ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    D_m_stat m ε δ ≤ D_m m ε δ γ hγ0 hγ1 ∧
    D_m m ε δ γ hγ0 hγ1 ≤ S_m m ε δ γ hγ0 hγ1 ∧
    S_m m ε δ γ hγ0 hγ1 ≤ S_m_fresh m ε δ γ hγ0 hγ1 ∧
    S_m_fresh m ε δ γ hγ0 hγ1 ≤ S_m_sym_fresh m ε δ γ hγ0 hγ1 := by
  let mc := binaryChain γ hγ0 hγ1
  let sym (n : ℕ) := horizonInfRisk mc boolToReal m (n + 1) ε δ IsSymmetricFreshOrHold
  let fresh (n : ℕ) := horizonInfRisk mc boolToReal m (n + 1) ε δ IsFreshOrHold
  let snap (n : ℕ) := horizonInfRisk mc boolToReal m (n + 1) ε δ IsSingleSnapshot
  let basic (n : ℕ) := horizonInfRisk mc boolToReal m (n + 1) ε δ (fun _ => True)
  have h₁ : liminf basic atTop ≤ liminf snap atTop :=
    liminf_le_liminf (.of_forall fun _ => horizonInfRisk_mono_class _ _ _ fun _ _ => trivial)
  have h₂ : liminf snap atTop ≤ liminf fresh atTop :=
    liminf_le_liminf (.of_forall fun _ => horizonInfRisk_mono_class _ _ _ fun _ h => h.toSingleSnapshot)
  have h₃ : liminf fresh atTop ≤ liminf sym atTop :=
    liminf_le_liminf (.of_forall fun _ => horizonInfRisk_mono_class _ _ _ fun _ h => h.toFreshOrHold)
  have hfinite : liminf sym atTop < ⊤ := by
    have hb : liminf sym atTop ≤ liminf (fun _ : ℕ => ENNReal.ofReal ((m : ℝ) ^ 2)) atTop :=
      liminf_le_liminf (.of_forall fun n => horizonInfRisk_le_square_users mc m n hε hδ _
        (zeroMechanism_isSymmetricFreshOrHold m (n + 1)))
    rw [liminf_const] at hb
    exact hb.trans_lt ENNReal.ofReal_lt_top
  have hstatic : horizonInfRisk (binaryChain 1 one_pos le_rfl) boolToReal m 1 ε δ
      (fun _ => True) ≤ liminf basic atTop := by
    rw [horizonInfRisk_one_eq_staticInfRisk]
    change staticInfRisk mc boolToReal m ε δ ≤ _
    calc
      staticInfRisk mc boolToReal m ε δ =
          liminf (fun _ : ℕ => staticInfRisk mc boolToReal m ε δ) atTop := (liminf_const _).symm
      _ ≤ liminf basic atTop :=
        liminf_le_liminf (.of_forall fun n => staticInfRisk_le_horizonInfRisk mc boolToReal m n ε δ _)
  exact ⟨ENNReal.toReal_mono (h₁.trans_lt (h₂.trans_lt (h₃.trans_lt hfinite))).ne hstatic,
    ENNReal.toReal_mono (h₂.trans_lt (h₃.trans_lt hfinite)).ne h₁,
    ENNReal.toReal_mono (h₃.trans_lt hfinite).ne h₂, ENNReal.toReal_mono hfinite.ne h₃⟩

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

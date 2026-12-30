import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.OperationalModel

/-!
# Cited Published Theorems as Explicit Named Hypotheses

These are proposition-valued interfaces, not new axioms. Some are
satisfied by theorems elsewhere in the development. Others have only
special-case checks below, which do not establish their full content.

The finite alphabet results use the connected support theorem
(`CitedCaratheodory`, El Gamal and Kim, App. C) and the classical
rate-distortion theorem (`CitedShannonRDDms`, Cover and Thomas, Ch. 10).
The fixed-rate Wagner input is proved by `TestChannel.wagner`.
`CitedKLChainRule` and the countable interface in GeneralLemmas specify
the KL identities in Lemma 1. Lemma 3 is cited through
`CitedCuffSoftCovering` for standard Borel input and output alphabets.
The general interface also permits a proof in a different measurable
space if its specific expectation inequality is independently supplied.

The diagonal Gaussian operational results have proofs independent of
these interfaces. In particular the Gaussian proofs use likelihood
bounds and quantized channels. They do not invoke general soft covering,
optimal transport attainment, Talagrand or the Qu formula. The corresponding
interfaces remain available for the alternate conditional proofs.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

/-- Point-mass distribution `δ_a` on a finite type `α`. -/
noncomputable def pointDist {α : Type*} [Fintype α] (a : α) : ProbDist α where
  pmf x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hne; exact ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_ext_ci {β : Type*} [Fintype β] {P Q : ProbDist β}
    (h : ∀ b, P.pmf b = Q.pmf b) : P = Q := by
  cases P; cases Q; congr; funext b; exact h b

/-! ### 1. Fenchel–Eggleston–Carathéodory Cardinality Bound (El Gamal & Kim 2011, App. C) -/

/-- **Cited Theorem (El Gamal & Kim 2011, Appendix C — Fenchel–Eggleston–Carathéodory):**
For any finite-alphabet Markov chain `X - U - Y` on `α × U × α` (`m = |α|`) and distortion `d`,
there exists a Markov chain `X - U' - Y` with `|U'| = 2m + 1` preserving `P_X`, `P_Y`,
`I(X; U)`, `I(Y; U)`, and `E[d(X, Y)]`. -/
structure CitedCaratheodory (α : Type*) [Fintype α] (d : α → α → ℝ) : Prop where
  reduce : ∀ {U : Type} [Fintype U] (J : ProbDist (α × U × α)),
    IsMarkovChain J →
    ∃ J' : ProbDist (α × Fin (2 * Fintype.card α + 1) × α),
      IsMarkovChain J' ∧
      J'.map (fun t => t.1) = J.map (fun t => t.1) ∧
      J'.map (fun t => t.2.2) = J.map (fun t => t.2.2) ∧
      mutualInfo (J'.map (fun t => (t.1, t.2.1))) = mutualInfo (J.map (fun t => (t.1, t.2.1))) ∧
      mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) = mutualInfo (J.map (fun t => (t.2.2, t.2.1))) ∧
      expectDist J' (fun t => d t.1 t.2.2) = expectDist J (fun t => d t.1 t.2.2)

/-- Non-vacuity check: `CitedCaratheodory` holds trivially on `Unit`. -/
theorem citedCaratheodory_nonvacuous (d : Unit → Unit → ℝ) : CitedCaratheodory Unit d := by
  constructor
  intro U _ J _
  let J' : ProbDist (Unit × Fin (2 * Fintype.card Unit + 1) × Unit) :=
    pointDist ((), (0, ()))
  have hmc : IsMarkovChain J' := by
    unfold IsMarkovChain
    rw [condMutualInfo_eq_zero_iff]
    apply probDist_ext_ci; rintro ⟨⟨⟩, ⟨⟩, u⟩
    have hQ : (J'.map (fun t => (t.1, t.2.2, t.2.1))).pmf ((), (), u) =
        if u = 0 then 1 else 0 := by
      unfold J' pointDist ProbDist.map; dsimp only
      rw [Finset.sum_eq_single ((), (0, ()))]
      · rw [ite_eq_left rfl]
        by_cases hu : u = 0
        · subst hu; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hu, ite_eq_right (by intro h; exact hu (Prod.mk.inj (Prod.mk.inj h).2).2.symm)]
      · intro x _ hne; rw [ite_eq_right hne, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hxz : ((J'.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2))).pmf ((), u) =
        if u = 0 then 1 else 0 := by
      rw [map_comp_eq]; unfold J' pointDist ProbDist.map; dsimp only [Function.comp_apply]
      rw [Finset.sum_eq_single ((), (0, ()))]
      · rw [ite_eq_left rfl]
        by_cases hu : u = 0
        · subst hu; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hu, ite_eq_right (by intro h; exact hu (Prod.mk.inj h).2.symm)]
      · intro x _ hne; rw [ite_eq_right hne, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hz : ((J'.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2)).pmf u =
        if u = 0 then 1 else 0 := by
      rw [map_comp_eq]; unfold J' pointDist ProbDist.map; dsimp only [Function.comp_apply]
      rw [Finset.sum_eq_single ((), (0, ()))]
      · rw [ite_eq_left rfl]
        by_cases hu : u = 0
        · subst hu; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hu, ite_eq_right (Ne.symm hu)]
      · intro x _ hne; rw [ite_eq_right hne, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ]
    change (if u = 0 then 1 else 0) =
      if ((J'.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2)).pmf u = 0 then 0 else
        ((J'.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2))).pmf ((), u) *
        ((J'.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2))).pmf ((), u) /
        ((J'.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2)).pmf u
    simp only [hxz, hz]
    by_cases hu : u = 0
    · subst hu; rw [ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hu]; norm_num
  have hunit_eq : ∀ (A B : ProbDist Unit), A = B := fun A B => by
    apply probDist_ext_ci; intro ⟨⟩
    have h1 := A.sum_one; have h2 := B.sum_one
    simp at h1 h2; linarith
  have hmi_J' : mutualInfo (J'.map (fun t => (t.1, t.2.1))) = 0 ∧
      mutualInfo (J'.map (fun t => (t.2.2, t.2.1))) = 0 := by
    have h0 : ∀ (Q : ProbDist (Unit × Fin (2 * Fintype.card Unit + 1))), mutualInfo Q = 0 := fun Q => by
      have hH1 : shannonEntropy Q.fst = 0 := by
        unfold shannonEntropy
        have h1 : Q.fst.pmf PUnit.unit = 1 := by simpa using Q.fst.sum_one
        rw [Fintype.sum_unique, show (default : Unit) = PUnit.unit from rfl, h1]
        simp [negPLogP, log2]
      have hle : mutualInfo Q ≤ shannonEntropy Q.fst := by
        have hnn := condEntropy_nonneg Q
        have hcr := shannonEntropy_chain_rule Q
        unfold mutualInfo; linarith
      exact le_antisymm (hH1 ▸ hle) (mutualInfo_nonneg Q)
    exact ⟨h0 _, h0 _⟩
  have hmi_J : mutualInfo (J.map (fun t => (t.1, t.2.1))) = 0 ∧
      mutualInfo (J.map (fun t => (t.2.2, t.2.1))) = 0 := by
    have h0 : ∀ (Q : ProbDist (Unit × U)), mutualInfo Q = 0 := fun Q => by
      have hH1 : shannonEntropy Q.fst = 0 := by
        unfold shannonEntropy
        have h1 : Q.fst.pmf PUnit.unit = 1 := by simpa using Q.fst.sum_one
        rw [Fintype.sum_unique, show (default : Unit) = PUnit.unit from rfl, h1]
        simp [negPLogP, log2]
      have hle : mutualInfo Q ≤ shannonEntropy Q.fst := by
        have hnn := condEntropy_nonneg Q
        have hcr := shannonEntropy_chain_rule Q
        unfold mutualInfo; linarith
      exact le_antisymm (hH1 ▸ hle) (mutualInfo_nonneg Q)
    exact ⟨h0 _, h0 _⟩
  refine ⟨J', hmc, hunit_eq _ _, hunit_eq _ _, by rw [hmi_J'.1, hmi_J.1], by rw [hmi_J'.2, hmi_J.2], ?_⟩
  unfold expectDist
  have h1 : ∑ t : Unit × Fin (2 * Fintype.card Unit + 1) × Unit,
      J'.pmf t * d t.1 t.2.2 = d () () := by
    calc ∑ t : Unit × Fin (2 * Fintype.card Unit + 1) × Unit, J'.pmf t * d t.1 t.2.2
        = ∑ t : Unit × Fin (2 * Fintype.card Unit + 1) × Unit, J'.pmf t * d () () :=
          Finset.sum_congr rfl fun t _ => rfl
      _ = d () () := by rw [← Finset.sum_mul, J'.sum_one, one_mul]
  have h2 : ∑ t : Unit × U × Unit, J.pmf t * d t.1 t.2.2 = d () () := by
    calc ∑ t : Unit × U × Unit, J.pmf t * d t.1 t.2.2
        = ∑ t : Unit × U × Unit, J.pmf t * d () () :=
          Finset.sum_congr rfl fun t _ => rfl
      _ = d () () := by rw [← Finset.sum_mul, J.sum_one, one_mul]
  rw [h1, h2]

/-! ### 2. Shannon's Classical Rate-Distortion Theorem (Cover & Thomas, Thms. 10.2.1 & 10.3.2) -/

/-- **Cited Theorem (Cover & Thomas, Thm. 10.2.1 — Shannon's Rate-Distortion Theorem, DMS):**
For any finite-alphabet DMS `P`, bounded distortion `d`, and `R ≥ 0`:
1. Achievability: there exists a sequence of deterministic-decoder `(n+1, R, 0, 0)` codes
   achieving distortion `≤ dmsDRD P d R`.
2. Converse: every sequence of `(n+1, R, R_c, R_d)` codes has `limsup D_n ≥ dmsDRD P d R`. -/
structure CitedShannonRDDms (α : Type*) [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    (R : ℝ) : Prop where
  achievable : ∃ C : ∀ n : ℕ, DmsCode α (n + 1) R 0 (0 : ℝ),
    limsup (fun n => (((C n).distortion P d le_rfl : ℝ) : EReal)) atTop ≤ (dmsDRD P d R : EReal)
  converse : ∀ (Rc : ℝ) (hRc : 0 ≤ Rc) (Rd : WithTop ℝ) (C : ∀ n : ℕ, DmsCode α (n + 1) R Rc Rd),
    (dmsDRD P d R : EReal) ≤ limsup (fun n => (((C n).distortion P d hRc : ℝ) : EReal)) atTop

/-- **Cited Theorem (Cover & Thomas, Thm. 10.3.2 — Gaussian Rate-Distortion Theorem):**
For a vector Gaussian source `N(0, diag(λ))` (`λ_i > 0`) under squared Euclidean distortion
and `R ≥ 0`:
1. Achievability: there exists a sequence of deterministic-decoder `(n+1, R, 0, 0)` codes
   (optimal vector quantizers) achieving `limsup D_n ≤ gaussDR lam R`.
2. Converse: every sequence of `(n+1, R, R_c, R_d)` codes with `0 ≤ R_c` has `limsup D_n ≥ gaussDR lam R`. -/
structure CitedShannonRDGauss {d : ℕ} (lam : Fin d → ℝ) (R : ℝ) : Prop where
  achievable : ∃ C : ∀ n : ℕ, GeneralCode (Fin d → ℝ) (n + 1) R 0 (0 : ℝ),
    limsup (fun n => (C n).distortion (vecGaussMeasure lam) sqEuclidDist) atTop ≤
      (gaussDR lam R : EReal)
  converse : ∀ (Rc : ℝ) (_hRc : 0 ≤ Rc) (Rd : WithTop ℝ) (C : ∀ n : ℕ, GeneralCode (Fin d → ℝ) (n + 1) R Rc Rd),
    (gaussDR lam R : EReal) ≤
      limsup (fun n => (C n).distortion (vecGaussMeasure lam) sqEuclidDist) atTop

/-- In dimension zero the source and reconstruction alphabets are singletons.
A one-message deterministic code attains the lower bound at every nonnegative rate. -/
theorem citedShannonRDGauss_nonvacuous (lam : Fin 0 → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    CitedShannonRDGauss lam R := by
  have hD : gaussDR lam R = 0 := by
    unfold gaussDR
    have hset : {v : ℝ | ∃ u : Fin 0 → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R ∧
        v = ∑ i : Fin 0, lam i * (2 : ℝ) ^ (-(2 * u i))} = {0} := by
      ext v
      simp [hR]
    rw [hset, csInf_singleton]
  let C : ∀ n : ℕ, GeneralCode (Fin 0 → ℝ) (n + 1) R 0 (0 : ℝ) := fun n =>
    { M := 1
      hM_pos := Nat.zero_lt_one
      hM_le := floorPow2_pos _ hR
      enc := fun _ _ => pointDist 0
      hEncMeas := fun _ _ => measurable_const
      dec := fun _ => Measure.dirac 0
      hDecProb := fun _ => by infer_instance
      hRd := by
        intro r hr _
        have hr0 : (0 : ℝ) = r := WithTop.coe_injective hr
        subst r
        refine ⟨fun _ => 0, ?_⟩
        intro m k
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [floorPow2] }
  constructor
  · refine ⟨C, ?_⟩
    simp [hD, GeneralCode.distortion, sqEuclidDist, limsup_const]
  · intro Rc _ Rd codes
    simp [hD, GeneralCode.distortion, sqEuclidDist, limsup_const]

/-- Non-vacuity check: `CitedShannonRDDms` holds for constant zero distortion `d ≡ 0`. -/
theorem citedShannonRDDms_nonvacuous {α : Type*} [Fintype α] [Nonempty α]
    (P : ProbDist α) {R : ℝ} (hR : 0 ≤ R) :
    CitedShannonRDDms α P (fun _ _ => 0) R := by
  have hprod_fst : (P.prod P).fst = P := by
    apply probDist_ext_ci; intro a
    change ∑ b, P.pmf a * P.pmf b = P.pmf a
    rw [← Finset.mul_sum, P.sum_one, mul_one]
  have hprod_snd : (P.prod P).snd = P := by
    apply probDist_ext_ci; intro b
    change ∑ a, P.pmf a * P.pmf b = P.pmf b
    rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hDRD0 : dmsDRD P (fun _ _ => 0) R = 0 := by
    unfold dmsDRD
    have hset : { val : ℝ | ∃ Q : ProbDist (α × α),
        Q.fst = P ∧ mutualInfo Q ≤ R ∧ val = expectDist Q (fun _ => 0) } = {0} := by
      ext val; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨Q, _, _, rfl⟩; simp [expectDist]
      · rintro rfl
        refine ⟨P.prod P, hprod_fst, ?_, by simp [expectDist]⟩
        have hmi : mutualInfo (P.prod P) = 0 := by
          rw [mutualInfo_eq_zero_iff_indep, hprod_fst, hprod_snd]
        linarith
    rw [hset, csInf_singleton]
  constructor
  · let a₀ : α := Classical.arbitrary α
    let C0 : ∀ n : ℕ, DmsCode α (n + 1) R 0 (0 : ℝ) := fun n =>
      { M := 1
        hM_pos := Nat.one_pos
        hM_le := floorPow2_pos (n + 1) hR
        enc := fun _ => pointDist ⟨0, Nat.one_pos⟩
        dec := fun _ => pointDist (fun _ => a₀)
        hRd := fun r _ h0 => by
          refine ⟨fun _ => fun _ => a₀, fun m k => ?_⟩
          have : Nonempty (Fin (floorPow2 (n + 1) r)) := ⟨⟨0, floorPow2_pos (n + 1) h0⟩⟩
          apply probDist_ext_ci; intro y
          unfold pointDist ProbDist.map ProbDist.uniform; dsimp only
          by_cases hy : y = (fun _ : Fin (n + 1) => a₀)
          · subst hy
            have hKpos : (0 : ℝ) < (floorPow2 (n + 1) r : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) h0
            simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hKpos]
          · rw [ite_eq_right hy]
            symm; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (Ne.symm hy) }
    refine ⟨C0, ?_⟩
    rw [hDRD0]
    have h0 : ∀ n : ℕ, (((C0 n).distortion P (fun _ _ => 0) le_rfl : ℝ) : EReal) = 0 := fun n => by
      simp [DmsCode.distortion, expectDist]
    simp_rw [h0]
    exact limsup_le_of_eventually_le (Eventually.of_forall fun _ => le_rfl)
  · intro Rc hRc Rd C
    rw [hDRD0]
    have h0 : ∀ n : ℕ, (0 : EReal) ≤ (((C n).distortion P (fun _ _ => 0) hRc : ℝ) : EReal) := fun n => by
      simp [DmsCode.distortion, expectDist]
    exact le_limsup_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact (h0 n).trans hn

/-! ### 3. Wagner (2022) Perfect-Realism Coding Theorem for DMS -/

/-- **Cited Theorem (Wagner 2022, Thm. 2 — Perfect-Realism Coding for DMS):**
For any finite-alphabet DMS `P`, bounded distortion `d`, and `R, R_c ≥ 0`,
`dmsDPerf P d R Rc` is operationally achievable under block TV at `P = 0`
(i.e. `TV(P_X^{⊗n}, P_{Y^n}) → 0`). -/
structure CitedWagnerPerfDms (α : Type*) [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    (R Rc : ℝ) (hRc : 0 ≤ Rc) : Prop where
  achievable : DmsAchievable P d (dmsPerTV P) R Rc ⊤ hRc (dmsDPerf P d R Rc) 0

/-- Non-vacuity check: `CitedWagnerPerfDms` holds at `R = 0` for any DMS by private sampling
`Y^n ~ P^{⊗n}` (zero TV identically!). -/
theorem citedWagnerPerfDms_nonvacuous {α : Type*} [Fintype α] (P : ProbDist α)
    (d : α → α → ℝ) (Rc : ℝ) (hRc : 0 ≤ Rc)
    (hD0 : expectDist (P.prod P) (fun p => d p.1 p.2) ≤ dmsDPerf P d 0 Rc) :
    CitedWagnerPerfDms α P d 0 Rc hRc := by
  let C : ∀ n : ℕ, DmsCode α (n + 1) 0 Rc ⊤ := fun n =>
    { M := 1
      hM_pos := Nat.one_pos
      hM_le := floorPow2_pos (n + 1) le_rfl
      enc := fun _ => pointDist ⟨0, Nat.one_pos⟩
      dec := fun _ => iidDist P (n + 1)
      hRd := fun _ h => absurd h (by simp) }
  constructor
  refine ⟨C, ?_, ?_⟩
  · refine limsup_le_of_eventually_le (Eventually.of_forall fun n => ?_)
    have hdist : (C n).distortion P d hRc = expectDist (P.prod P) (fun p => d p.1 p.2) := by
      unfold DmsCode.distortion expectDist DmsCode.jointLaw
      have hK : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [C]
      simp_rw [Fin.sum_univ_one]
      have hinner : ∀ x : Fin (n + 1) → α,
          ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
            (pointDist (0 : Fin 1)).pmf 0 *
            (iidDist P (n + 1)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i) =
          ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
            ∑ i : Fin (n + 1), d (x i) (y i) := fun x => by
        dsimp only [pointDist]
        simp only [↓reduceIte, mul_one]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp [ne_of_gt hK]
      trans (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
            ∑ i : Fin (n + 1), d (x i) (y i)
      · congr 1
        refine Finset.sum_congr rfl fun x _ => hinner x
      · have hsum_i : ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
              ∑ i : Fin (n + 1), d (x i) (y i) =
            ∑ i : Fin (n + 1), ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y * d (x i) (y i) := by
          simp_rw [Finset.mul_sum]
          calc ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α, ∑ i : Fin (n + 1),
                  (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y * d (x i) (y i)
              = ∑ x : Fin (n + 1) → α, ∑ i : Fin (n + 1), ∑ y : Fin (n + 1) → α,
                  (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y * d (x i) (y i) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ i : Fin (n + 1), ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
                  (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y * d (x i) (y i) :=
                Finset.sum_comm
        rw [hsum_i]
        have hcoord : ∀ i : Fin (n + 1),
            ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y * d (x i) (y i) =
            ∑ p : α × α, (P.prod P).pmf p * d p.1 p.2 := fun i => by
          have hx : ∀ y : Fin (n + 1) → α,
              ∑ x : Fin (n + 1) → α, (iidDist P (n + 1)).pmf x * d (x i) (y i) =
              ∑ a : α, P.pmf a * d a (y i) := fun y =>
            iidDist_sum_coord P (fun a => d a (y i)) i
          calc ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
                  (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y * d (x i) (y i)
              = ∑ y : Fin (n + 1) → α, (iidDist P (n + 1)).pmf y *
                  ∑ x : Fin (n + 1) → α, (iidDist P (n + 1)).pmf x * d (x i) (y i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
            _ = ∑ y : Fin (n + 1) → α, (iidDist P (n + 1)).pmf y *
                  ∑ a : α, P.pmf a * d a (y i) := by simp_rw [hx]
            _ = ∑ a : α, P.pmf a * ∑ y : Fin (n + 1) → α, (iidDist P (n + 1)).pmf y * d a (y i) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ a : α, P.pmf a * ∑ b : α, P.pmf b * d a b := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [iidDist_sum_coord P (fun b => d a b) i]
            _ = ∑ p : α × α, (P.prod P).pmf p * d p.1 p.2 := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by simp [ProbDist.prod]; ring
        simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Fintype.sum_prod_type]
        field_simp [ne_of_gt hn]
    rw [hdist]
    exact EReal.coe_le_coe_iff.mpr hD0
  · refine limsup_le_of_eventually_le (Eventually.of_forall fun n => ?_)
    have hout : (C n).outputDist P hRc = iidDist P (n + 1) := by
      have hK : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
      apply probDist_ext_ci; intro y
      unfold DmsCode.outputDist ProbDist.map DmsCode.jointLaw; dsimp only
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [C]
      simp_rw [Fin.sum_univ_one]
      have hinner : ∀ x : Fin (n + 1) → α,
          ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
            (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              (pointDist (0 : Fin 1)).pmf 0 *
              (iidDist P (n + 1)).pmf y' else 0) =
          (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y := fun x => by
        have hsy : ∀ k : Fin (floorPow2 (n + 1) Rc),
            ∑ y' : Fin (n + 1) → α,
              (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                (pointDist (0 : Fin 1)).pmf 0 *
                (iidDist P (n + 1)).pmf y' else 0) =
            (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              (iidDist P (n + 1)).pmf y := fun k => by
          rw [Finset.sum_eq_single y]
          · simp [pointDist]
          · intro y' _ hne; exact ite_eq_right hne
          · intro h; exact absurd (Finset.mem_univ _) h
        trans ∑ k : Fin (floorPow2 (n + 1) Rc),
            (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              (iidDist P (n + 1)).pmf y
        · exact Finset.sum_congr rfl fun k _ => hsy k
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hK]
      trans ∑ x : Fin (n + 1) → α, (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hinner x]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y' _ => ?_
        by_cases h : y' = y <;> simp [h]
      · rw [← Finset.sum_mul, (iidDist P (n + 1)).sum_one, one_mul]
    unfold dmsPerTV; rw [hout, tvDistance_self]

/-! ### 4. General-Alphabet KL Chain Rule & Superadditivity (Lemma 1 Input) -/

/-- **Cited Theorem (Cover & Thomas / Polyanskiy–Wu — General-Alphabet KL Chain Rule &
Superadditivity):**
For a general measurable alphabet `Z`, reference probability measure `PX`, finite discrete `V`
with law `PV`, conditional probability laws `Q_cond v` on `Fin n → Z`, mixture
`Q_Zn = ∑ v, PV(v) • Q_cond v`, and time-shared marginal `Q_ZT = (1/n) ∑_t Q_{Z_t}`:
1. Chain rule: `∑ v, PV(v) * klDiv_bits (Q_cond v) PX^{⊗n} = I_Q(Z^n; V) + klDiv_bits Q_Zn PX^{⊗n}`.
2. Superadditivity relative to product measure for `Q_cond v` and `Q_Zn`.
3. Single-letter chain rule for `Z_T` and `(V, T)` (`T ~ Unif(Fin n)`).
4. Convexity of `klDiv(· ‖ PX)` on uniform time-sharing. -/
structure CitedKLChainRule {Z V : Type*} [MeasurableSpace Z] [Fintype V]
    (n : ℕ) (PX : Measure Z) [IsProbabilityMeasure PX]
    (PV : ProbDist V) (Q_cond : V → Measure (Fin n → Z))
    (Q_Zn : Measure (Fin n → Z)) (Q_ZT : Measure Z)
    (IZnV IZT_VT : ℝ) : Prop where
  hQ_Zn : Q_Zn = ∑ v : V, ENNReal.ofReal (PV.pmf v) • Q_cond v
  hQ_ZT : Q_ZT = ((n : ℝ≥0∞)⁻¹) • ∑ t : Fin n, Q_Zn.map (fun z => z t)
  chain_n :
    (∑ v : V, (PV.pmf v : EReal) * klDivBits (Q_cond v) (GeneralCode.iidMeasure PX n)) =
    (IZnV : EReal) + klDivBits Q_Zn (GeneralCode.iidMeasure PX n)
  superadd_cond : ∀ v : V,
    (∑ t : Fin n, klDivBits ((Q_cond v).map (fun z => z t)) PX) ≤
    klDivBits (Q_cond v) (GeneralCode.iidMeasure PX n)
  superadd_marg :
    (∑ t : Fin n, klDivBits (Q_Zn.map (fun z => z t)) PX) ≤
    klDivBits Q_Zn (GeneralCode.iidMeasure PX n)
  chain_T :
    ((1 / (n : ℝ) : ℝ) : EReal) *
      (∑ v : V, (PV.pmf v : EReal) * ∑ t : Fin n, klDivBits ((Q_cond v).map (fun z => z t)) PX) =
    (IZT_VT : EReal) + klDivBits Q_ZT PX
  convex_T :
    klDivBits Q_ZT PX ≤
    ((1 / (n : ℝ) : ℝ) : EReal) * ∑ t : Fin n, klDivBits (Q_Zn.map (fun z => z t)) PX

/-- Non-vacuity check: `CitedKLChainRule` holds trivially for `Q_cond v = PX^{⊗n}`, `I = 0`. -/
theorem citedKLChainRule_nonvacuous {Z V : Type*} [MeasurableSpace Z] [Fintype V]
    {n : ℕ} (hn : 0 < n) (PX : Measure Z) [IsProbabilityMeasure PX] (PV : ProbDist V) :
    CitedKLChainRule n PX PV (fun _ => GeneralCode.iidMeasure PX n)
      (GeneralCode.iidMeasure PX n) PX 0 0 := by
  have : IsProbabilityMeasure (GeneralCode.iidMeasure PX n) := by
    unfold GeneralCode.iidMeasure; infer_instance
  have hkl0 : klDivBits (GeneralCode.iidMeasure PX n) (GeneralCode.iidMeasure PX n) = 0 := by
    unfold klDivBits; simp [InformationTheory.klDiv_self]
  have hkl0' : klDivBits PX PX = 0 := by
    unfold klDivBits; simp [InformationTheory.klDiv_self]
  have hmap : ∀ t : Fin n, (GeneralCode.iidMeasure PX n).map (fun z => z t) = PX := fun t => by
    unfold GeneralCode.iidMeasure
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => PX) t).map_eq
  have hsum_v : ∑ v : V, ENNReal.ofReal (PV.pmf v) • GeneralCode.iidMeasure PX n =
      GeneralCode.iidMeasure PX n := by
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun v _ => PV.nonneg v),
        PV.sum_one, ENNReal.ofReal_one, one_smul]
  have hsum_t : ((n : ℝ≥0∞)⁻¹) • ∑ t : Fin n, (GeneralCode.iidMeasure PX n).map (fun z => z t) =
      PX := by
    simp_rw [hmap, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext s _
    simp only [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [← mul_assoc]
    have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    rw [ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top n), one_mul]
  exact
    { hQ_Zn := hsum_v.symm
      hQ_ZT := hsum_t.symm
      chain_n := by simp [hkl0]
      superadd_cond := fun _ => by simp [hmap, hkl0, hkl0']
      superadd_marg := by simp [hmap, hkl0, hkl0']
      chain_T := by simp [hmap, hkl0']
      convex_T := by simp [hmap, hkl0'] }

/-! ### 5. Cuff (2013, Thm. VII.1) General-Alphabet TV Soft-Covering Lemma (Lemma 3) -/

section SoftCovering

variable {U T : Type*} [MeasurableSpace U] [MeasurableSpace T]

/-- The conditional output distribution for one input block. -/
noncomputable def blockChannel (W : U → Measure T) {n : ℕ} (u : Fin n → U) :
    Measure (Fin n → T) := Measure.pi (fun i => W (u i))

/-- The uniform mixture for a fixed realized codebook. -/
noncomputable def bookMixture (W : U → Measure T) {n N : ℕ} (b : Fin N → Fin n → U) :
    Measure (Fin n → T) :=
  (N : ℝ≥0∞)⁻¹ • ∑ j, blockChannel W (b j)

/-- Expectation under the product law of the independent codewords. -/
noncomputable def bookExpectedTV (PU : Measure U) (W : U → Measure T) (ν : Measure T)
    (n N : ℕ) : ℝ :=
  (∫⁻ b, ENNReal.ofReal (tvMeasure (bookMixture W b) (GeneralCode.iidMeasure ν n))
      ∂(GeneralCode.iidMeasure (GeneralCode.iidMeasure PU n) N)).toReal

/-- Condition on the input block. Comparing the likelihood ratio directly with
two to the threshold also treats a zero density correctly. -/
noncomputable def bookTail (PU : Measure U) (W : U → Measure T) (ν : Measure T)
    (n : ℕ) (α : ℝ) : ℝ :=
  (∫⁻ u, blockChannel W u {t |
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * α)) <
      (blockChannel W u).rnDeriv (GeneralCode.iidMeasure ν n) t}
    ∂(GeneralCode.iidMeasure PU n)).toReal

/-- The general-alphabet soft-covering inequality cited from Cuff, Section VII-A.
The kernel, its marginal and absolute continuity are required explicitly. -/
structure CitedCuffSoftCovering (PU : Measure U) [IsProbabilityMeasure PU]
    (W : U → Measure T) (ν : Measure T) [IsProbabilityMeasure ν] : Prop where
  bound : (∀ u, IsProbabilityMeasure (W u)) →
    (∀ A, MeasurableSet A → Measurable (fun u => W u A)) →
    (∀ A, MeasurableSet A → ν A = ∫⁻ u, W u A ∂PU) →
    (∀ᵐ u ∂PU, W u ≪ ν) →
    ∀ (n N : ℕ), 0 < N → ∀ α : ℝ,
      bookExpectedTV PU W ν n N ≤ bookTail PU W ν n α +
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * α) / (N : ℝ))

/-- A constant channel produces the target law for every nonempty codebook. -/
theorem constant_bookMixture (ν : Measure T) {n N : ℕ} (hN : 0 < N)
    (b : Fin N → Fin n → U) :
    bookMixture (fun _ => ν) b = GeneralCode.iidMeasure ν n := by
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  unfold bookMixture blockChannel GeneralCode.iidMeasure
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel hn
      (ENNReal.natCast_ne_top _), one_smul]

/-- The cited bound holds simultaneously for all thresholds and block lengths
for a constant channel, with the actual marginal and domination witnesses. -/
theorem citedCuffSoftCovering_nonvacuous (PU : Measure U) [IsProbabilityMeasure PU]
    (ν : Measure T) [IsProbabilityMeasure ν] :
    CitedCuffSoftCovering PU (fun _ => ν) ν ∧
    (∀ A, MeasurableSet A → ν A = ∫⁻ _u, ν A ∂PU) ∧ (∀ᵐ _u ∂PU, ν ≪ ν) := by
  refine ⟨⟨?_⟩, fun A _ => by simp, Filter.Eventually.of_forall fun _ => Measure.AbsolutelyContinuous.rfl⟩
  intro _ _ _ _ n N hN α
  have heq : tvMeasure (GeneralCode.iidMeasure ν n) (GeneralCode.iidMeasure ν n) = 0 := by
    unfold tvMeasure
    have hs : {r : ℝ | ∃ A : Set (Fin n → T), MeasurableSet A ∧
        r = |((GeneralCode.iidMeasure ν n) A).toReal -
          ((GeneralCode.iidMeasure ν n) A).toReal|} = {0} := by
      ext r
      simp only [Set.mem_setOf_eq, sub_self, abs_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => ⟨∅, MeasurableSet.empty, hr⟩⟩
    rw [hs, csSup_singleton]
  unfold bookExpectedTV
  simp_rw [constant_bookMixture ν hN, heq]
  simp only [ENNReal.ofReal_zero, lintegral_zero, ENNReal.toReal_zero]
  unfold bookTail
  positivity

end SoftCovering

/-! ### 6. Existence of Optimal `W_2` Couplings (Villani, *Optimal Transport*, Thm. 4.1) -/

/-- **Cited Theorem (Villani, *Optimal Transport*, Thm. 4.1 — Existence of Optimal Quadratic
Couplings):**
For probability measures `μ, ν` on `Fin n → Fin d → ℝ` with finite second moments, there exists
a coupling `π` attaining `generalPerW2`. -/
structure CitedOptimalCoupling {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] : Prop where
  exists_optimal : ∀ (n : ℕ) (_hn : 0 < n) (ν : Measure (Fin n → Fin d → ℝ))
      [IsProbabilityMeasure ν] (P_n : ℝ),
    generalPerW2 μ n ν ≤ (P_n : EReal) →
    ∃ π : Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)),
      IsCoupling (GeneralCode.iidMeasure μ n) ν π ∧
      ((n : ℝ≥0∞)⁻¹ * ∫⁻ p, (∑ t : Fin n, sqEuclidDist (p.1 t) (p.2 t)) ∂π).toEReal ≤ (P_n : EReal)

/-- Non-vacuity check: the diagonal coupling of `μ^{⊗n}` with itself is a valid coupling. -/
theorem citedOptimalCoupling_diag_nonvacuous {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (n : ℕ) :
    let μn := GeneralCode.iidMeasure μ n
    IsCoupling μn μn (μn.map (fun x => (x, x))) := by
  intro μn
  have : IsProbabilityMeasure μn := by unfold μn GeneralCode.iidMeasure; infer_instance
  have hdiag : Measurable (fun x : Fin n → Fin d → ℝ => (x, x)) :=
    measurable_id.prodMk measurable_id
  refine ⟨⟨by rw [Measure.map_apply hdiag MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd hdiag]; exact Measure.map_id

/-! ### 7. Talagrand's `T_2` Transportation Inequality (Talagrand 1996) -/

/-- **Cited Theorem (Talagrand 1996 — Gaussian `T_2` Transportation Inequality):**
For a diagonal Gaussian `μ = N(0, diag(λ))` (`λ_i > 0`) and any probability measure `Q` on
`Fin n → Fin d → ℝ` with `klDivBits Q μ^{⊗n} ≤ C`, there exists a coupling `π ∈ Π(Q, μ^{⊗n})`
whose `i`-th coordinate normalized squared transport cost is at most
`(2 λ_i / n) * (C * ln 2)`. -/
structure CitedTalagrandT2 {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) : Prop where
  transport : ∀ (n : ℕ) (_hn : 0 < n) (Q : Measure (Fin n → Fin d → ℝ)) [IsProbabilityMeasure Q]
      (C : ℝ) (_hC : 0 ≤ C),
    klDivBits Q (GeneralCode.iidMeasure (vecGaussMeasure lam) n) ≤ (C : EReal) →
    ∃ π : Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)),
      IsCoupling Q (GeneralCode.iidMeasure (vecGaussMeasure lam) n) π ∧
      ∀ i : Fin d,
        ((n : ℝ≥0∞)⁻¹ * ∫⁻ p, (∑ t : Fin n, ENNReal.ofReal ((p.1 t i - p.2 t i) ^ 2)) ∂π).toEReal ≤
          (((2 * lam i / (n : ℝ)) * (C * Real.log 2) : ℝ) : EReal)

/-- Non-vacuity check: for `Q = μ^{⊗n}` and `C = 0`, the diagonal coupling satisfies Talagrand's
bound with cost `0 ≤ 0`. -/
theorem citedTalagrandT2_self_nonvacuous {d : ℕ} (lam : Fin d → ℝ) (n : ℕ) (i : Fin d) :
    let μn := GeneralCode.iidMeasure (vecGaussMeasure lam) n
    ((n : ℝ≥0∞)⁻¹ * ∫⁻ p, (∑ t : Fin n, ENNReal.ofReal ((p.1 t i - p.2 t i) ^ 2))
      ∂(μn.map (fun x => (x, x)))).toEReal ≤ (0 : EReal) := by
  intro μn
  have hdiag : Measurable (fun x : Fin n → Fin d → ℝ => (x, x)) :=
    measurable_id.prodMk measurable_id
  rw [lintegral_map (by fun_prop) hdiag]
  simp

/-! ### 8. Qu, Chen, Yu, Xu (2025, Thm. 2) for Scalar Gaussian `W_2^2` at `R_d = ∞` ONLY -/

/-- **Cited Theorem (Qu, Chen, Yu, Xu 2025, Thm. 2 — Scalar Gaussian `W_2^2` at `R_d = ∞` ONLY):**
For a scalar Gaussian `X ~ N(0, σ²)` (`σ² > 0`) with unlimited decoder randomness (`R_d = ∞`),
`D*_{W_2}(R, R_c, ∞, P) = F + [√G - √P]_+^2`.
Used **only** in Corollary 1(b) to compare finite `R_d` against `R_d = ∞`. -/
structure CitedQuEtAl2025 (σ2 R Rc P : ℝ) : Prop where
  eq_formula :
    generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
      (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2))) R Rc ⊤ P =
    ((scalarW2F σ2 R +
      (max (Real.sqrt (scalarW2G σ2 R Rc) - Real.sqrt P) 0) ^ 2 : ℝ) : EReal)

/-- Non-vacuity check: at `P = σ²`, `R = 0`, `R_c = 0`, the Qu et al. formula equals `σ²`. -/
theorem citedQuEtAl2025_formula_at_zero {σ2 : ℝ} (hσ : 0 < σ2) :
    scalarW2F σ2 0 + (max (Real.sqrt (scalarW2G σ2 0 0) - Real.sqrt σ2) 0) ^ 2 = σ2 := by
  unfold scalarW2F scalarW2G
  have hG : σ2 * (2 - (2 : ℝ) ^ (-(2 * (0 : ℝ))) -
      2 * Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * (0 : ℝ)))) * (1 - (2 : ℝ) ^ (-(2 * ((0 : ℝ) + 0)))))) = σ2 := by
    norm_num
  rw [hG]; simp [hσ.le]

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness

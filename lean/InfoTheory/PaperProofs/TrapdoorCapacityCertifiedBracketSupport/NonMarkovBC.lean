import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.NonMarkovA

/-!
# Strict Fixed-Order Rate Gap and Arbitrary Initial Distributions (Theorem 2(b)–(c))

This module completes **Theorem 2 (`thm:nonmarkov`)**:
1. **Part (b) (`thm_nonmarkov_b`, `thm_nonmarkov_b_sSup`)**: For every fixed order `r`,
   `sup { R(X) : X stationary order-r Markov } < C_TD`.
   Proved by compactness of the finite-dimensional stationary Markov manifold `M_r`,
   continuity of `shannonEntropy ∘ Q_nu ∘ markovNu` and `jointMismatchRate`, and
   Theorem 2(a) (`thm_nonmarkov_a`).
2. **Part (c) (`thm_nonmarkov_c`, `thm_nonmarkov_c_limsup`)**: For every time-homogeneous
   order-`r` Markov kernel `κ`, arbitrary initial context distribution `π₀`, and initial
   ball `s₀`, `limsup_{n → ∞} (1 / n) I(X^n; Ỹ^n) < C_TD`.
   Proved via the empirical joint-state distribution `empJointDist κ π₀ s₀ n` on
   `JointState r`, telescoping stationarity defect `≤ 1 / n`, exact mismatch identity
   from Lemma 1 (`lemma_belief_inputLaw`), chain rule + concavity of conditional entropy
   (`entropy_prefix_step_le_slice` + `mutualInfo_nonneg`), compactness of `ProbDist (JointState r)`,
   and Theorem 2(a).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Set Filter Topology

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Continuity of Entropy and Markov Functionals -/

lemma negPLogP_eq_neg_max_mul_log (p : ℝ) :
    negPLogP p = -(max p 0 * Real.log (max p 0)) / Real.log 2 := by
  unfold negPLogP log2
  by_cases hp : p ≤ 0
  · rw [if_pos hp, max_eq_right hp, zero_mul, neg_zero, zero_div]
  · have hpos : 0 < p := lt_of_not_ge hp
    rw [if_neg hp, max_eq_left (le_of_lt hpos)]
    ring

lemma continuous_negPLogP : Continuous negPLogP := by
  have h : negPLogP = fun p => -(max p 0 * Real.log (max p 0)) / Real.log 2 :=
    funext negPLogP_eq_neg_max_mul_log
  rw [h]
  exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _

lemma continuous_finset_sum_nm {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_finset_prod_nm {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Raw step probability `p_step(κ, c, x)` as a function of raw probabilities `κ : (Fin r → Bool) → ℝ`. -/
def rawStepProb {r : ℕ} (p : (Fin r → Bool) → ℝ) (c : Fin r → Bool) (x : Bool) : ℝ :=
  if x then p c else 1 - p c

lemma continuous_rawStepProb {r : ℕ} (c : Fin r → Bool) (x : Bool) :
    Continuous (fun p : (Fin r → Bool) → ℝ => rawStepProb p c x) := by
  cases x
  · change Continuous (fun p : (Fin r → Bool) → ℝ => 1 - p c)
    exact continuous_const.sub (continuous_apply c)
  · change Continuous (fun p : (Fin r → Bool) → ℝ => p c)
    exact continuous_apply c

/-- Raw joint-state transition probability as a continuous function of `p : (Fin r → Bool) → ℝ`. -/
noncomputable def rawJointStepProb {r : ℕ} (p : (Fin r → Bool) → ℝ) (z z' : JointState r) : ℝ :=
  ∑ x : Bool, ∑ coin : Bool,
    if (shiftContext z.1 x, (trapdoorStep z.2 x coin).2) = z' then
      rawStepProb p z.1 x * (1 / 2 : ℝ)
    else 0

lemma continuous_rawJointStepProb {r : ℕ} (z z' : JointState r) :
    Continuous (fun p : (Fin r → Bool) → ℝ => rawJointStepProb p z z') := by
  unfold rawJointStepProb
  refine continuous_finset_sum_nm _ fun x _ => continuous_finset_sum_nm _ fun coin _ => ?_
  by_cases h : (shiftContext z.1 x, (trapdoorStep z.2 x coin).2) = z'
  · simp only [h, ↓reduceIte]
    exact (continuous_rawStepProb z.1 x).mul continuous_const
  · simp only [h, ↓reduceIte]; exact continuous_const

/-- Raw `markovInputProb` as a continuous function of `p : (Fin r → Bool) → ℝ`. -/
noncomputable def rawMarkovInputProb {r n : ℕ} (p : (Fin r → Bool) → ℝ)
    (c₀ : Fin r → Bool) (x : Fin n → Bool) : ℝ :=
  ∏ t : Fin n, rawStepProb p (contextNat c₀ x t.1) (x t)

lemma continuous_rawMarkovInputProb {r n : ℕ} (c₀ : Fin r → Bool) (x : Fin n → Bool) :
    Continuous (fun p : (Fin r → Bool) → ℝ => rawMarkovInputProb p c₀ x) := by
  unfold rawMarkovInputProb
  exact continuous_finset_prod_nm _ fun t _ => continuous_rawStepProb _ _

/-- Raw output probability `(Q_nu (markovNu κ π n)).pmf y` as a continuous function of `(p, q)`. -/
noncomputable def rawOutProb {r n : ℕ} (p : (Fin r → Bool) → ℝ) (q : JointState r → ℝ)
    (y : Fin n → Bool) : ℝ :=
  ∑ bx : Bool × (Fin n → Bool),
    ∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
      if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
        (∑ c : Fin r → Bool, q (c, bxc.1.1) * rawMarkovInputProb p c bxc.1.2) * (coinDist n).pmf bxc.2
      else 0

lemma continuous_rawOutProb {r n : ℕ} (y : Fin n → Bool) :
    Continuous (fun pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) => rawOutProb pq.1 pq.2 y) := by
  unfold rawOutProb
  refine continuous_finset_sum_nm _ fun bx _ => continuous_finset_sum_nm _ fun bxc _ => ?_
  by_cases h : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y)
  · simp only [h, ↓reduceIte]
    refine Continuous.mul ?_ continuous_const
    refine continuous_finset_sum_nm _ fun c _ => ?_
    exact ((continuous_apply (c, bxc.1.1)).comp continuous_snd).mul
      ((continuous_rawMarkovInputProb c bxc.1.2).comp continuous_fst)
  · simp only [h, ↓reduceIte]; exact continuous_const

/-- Raw output entropy `shannonEntropy (Q_nu (markovNu κ π n))` as a continuous function of `(p, q)`. -/
noncomputable def rawOutEntropy {r : ℕ} (n : ℕ) (p : (Fin r → Bool) → ℝ) (q : JointState r → ℝ) : ℝ :=
  ∑ y : Fin n → Bool, negPLogP (rawOutProb p q y)

lemma continuous_rawOutEntropy {r : ℕ} (n : ℕ) :
    Continuous (fun pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) => rawOutEntropy n pq.1 pq.2) := by
  unfold rawOutEntropy
  exact continuous_finset_sum_nm _ fun y _ => continuous_negPLogP.comp (continuous_rawOutProb y)

/-- Raw mismatch rate `jointMismatchRate κ π` as a continuous function of `(p, q)`. -/
noncomputable def rawMismatchRate {r : ℕ} (p : (Fin r → Bool) → ℝ) (q : JointState r → ℝ) : ℝ :=
  ∑ z : JointState r, q z * rawStepProb p z.1 (!z.2)

lemma continuous_rawMismatchRate {r : ℕ} :
    Continuous (fun pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) => rawMismatchRate pq.1 pq.2) := by
  unfold rawMismatchRate
  exact continuous_finset_sum_nm _ fun z _ =>
    ((continuous_apply z).comp continuous_snd).mul
      ((continuous_rawStepProb z.1 (!z.2)).comp continuous_fst)

lemma rawOutEntropy_eq {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r)) (n : ℕ) :
    rawOutEntropy n κ.probOne π.pmf = shannonEntropy (Q_nu (markovNu κ π n)) := by
  unfold rawOutEntropy shannonEntropy
  refine Finset.sum_congr rfl fun y _ => congrArg negPLogP ?_
  unfold rawOutProb Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod markovNu
  dsimp only
  refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun bxc _ => ?_
  by_cases h : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y)
  · rw [if_pos h, if_pos h]
    congr 1
  · rw [if_neg h, if_neg h]

lemma rawMismatchRate_eq {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r)) :
    rawMismatchRate κ.probOne π.pmf = jointMismatchRate κ π := rfl

/-! ### 2. Compactness of `M_r` and Theorem 2(b) -/

/-- The compact set `M_r` of stationary order-`r` Markov pairs `(κ, π)` in Euclidean space. -/
def markovManifold (r : ℕ) : Set (((Fin r → Bool) → ℝ) × (JointState r → ℝ)) :=
  { pq | (∀ c, 0 ≤ pq.1 c ∧ pq.1 c ≤ 1) ∧
         (∀ z, 0 ≤ pq.2 z) ∧
         (∑ z : JointState r, pq.2 z = 1) ∧
         (∀ z' : JointState r, ∑ z : JointState r, pq.2 z * rawJointStepProb pq.1 z z' = pq.2 z') }

lemma markovManifold_isCompact (r : ℕ) : IsCompact (markovManifold r) := by
  let box : Set (((Fin r → Bool) → ℝ) × (JointState r → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin r → Bool => Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : JointState r => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : markovManifold r ⊆ box := by
    rintro ⟨p, q⟩ ⟨hp, hq_nn, hq_sum, _⟩
    refine ⟨fun c _ => hp c, fun z _ => ⟨hq_nn z, ?_⟩⟩
    calc q z ≤ ∑ w : JointState r, q w :=
          Finset.single_le_sum (fun w _ => hq_nn w) (Finset.mem_univ z)
      _ = 1 := hq_sum
  have hclosed : IsClosed (markovManifold r) := by
    have h1 : IsClosed { pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) | ∀ c, 0 ≤ pq.1 c ∧ pq.1 c ≤ 1 } := by
      have : { pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) | ∀ c, 0 ≤ pq.1 c ∧ pq.1 c ≤ 1 } =
          ⋂ c : Fin r → Bool, { pq | 0 ≤ pq.1 c } ∩ { pq | pq.1 c ≤ 1 } := by ext; simp
      rw [this]
      exact isClosed_iInter fun c =>
        (isClosed_le continuous_const ((continuous_apply c).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply c).comp continuous_fst) continuous_const)
    have h2 : IsClosed { pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) | ∀ z, 0 ≤ pq.2 z } := by
      have : { pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) | ∀ z, 0 ≤ pq.2 z } =
          ⋂ z : JointState r, { pq | 0 ≤ pq.2 z } := by ext; simp
      rw [this]
      exact isClosed_iInter fun z =>
        isClosed_le continuous_const ((continuous_apply z).comp continuous_snd)
    have h3 : IsClosed { pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) | ∑ z : JointState r, pq.2 z = 1 } :=
      isClosed_eq (continuous_finset_sum_nm _ fun z _ => (continuous_apply z).comp continuous_snd) continuous_const
    have h4 : IsClosed { pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) |
        ∀ z' : JointState r, ∑ z : JointState r, pq.2 z * rawJointStepProb pq.1 z z' = pq.2 z' } := by
      have : { pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) |
          ∀ z' : JointState r, ∑ z : JointState r, pq.2 z * rawJointStepProb pq.1 z z' = pq.2 z' } =
          ⋂ z' : JointState r, { pq | ∑ z : JointState r, pq.2 z * rawJointStepProb pq.1 z z' = pq.2 z' } := by
        ext; simp
      rw [this]
      exact isClosed_iInter fun z' =>
        isClosed_eq
          (continuous_finset_sum_nm _ fun z _ =>
            ((continuous_apply z).comp continuous_snd).mul ((continuous_rawJointStepProb z z').comp continuous_fst))
          ((continuous_apply z').comp continuous_snd)
    have hset : markovManifold r =
        ((({ pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) | ∀ c, 0 ≤ pq.1 c ∧ pq.1 c ≤ 1 } ∩
           { pq | ∀ z, 0 ≤ pq.2 z }) ∩
          { pq | ∑ z : JointState r, pq.2 z = 1 }) ∩
         { pq | ∀ z' : JointState r, ∑ z : JointState r, pq.2 z * rawJointStepProb pq.1 z z' = pq.2 z' }) := by
      ext ⟨p, q⟩; simp [markovManifold, and_assoc]
    rw [hset]
    exact ((h1.inter h2).inter h3).inter h4
  exact hbox.of_isClosed_subset hclosed hsub

/-- All-zero deterministic Markov kernel and its stationary point mass at `(0^r, false)`. -/
def zeroMarkovKernel (r : ℕ) : MarkovKernel r :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ => by norm_num⟩

def zeroJointDist (r : ℕ) : ProbDist (JointState r) where
  pmf z := if z = (zeroCtx r, false) then 1 else 0
  nonneg z := by split_ifs <;> norm_num
  sum_one := by
    rw [Finset.sum_eq_single (zeroCtx r, false)]
    · simp
    · intro z _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma zeroJointDist_stationary (r : ℕ) :
    IsJointStationary (zeroMarkovKernel r) (zeroJointDist r) := by
  intro z'
  rw [Finset.sum_eq_single (zeroCtx r, false)]
  · simp only [zeroJointDist, ↓reduceIte, one_mul]
    unfold jointStepProb
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hsc : shiftContext (zeroCtx r) false = zeroCtx r := by
      funext i; unfold shiftContext zeroCtx; split_ifs <;> rfl
    simp only [zeroMarkovKernel, MarkovKernel.stepProb, ↓reduceIte, Bool.false_eq_true, sub_zero,
      zero_mul, ite_self, add_zero, trapdoorStep_false, trapdoorStep_true, hsc]
    by_cases hz : (zeroCtx r, false) = z'
    · rw [if_pos hz, if_pos hz.symm]; ring
    · rw [if_neg hz, if_neg (Ne.symm hz)]; ring
  · intro z _ hne; simp [zeroJointDist, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Theorem 2(b) (`thm:nonmarkov`)**:
For every fixed order `r : ℕ`, there exists a strict upper bound `B < C_TD` on the
stationary mutual information rate of all stationary order-`r` Markov inputs. -/
theorem thm_nonmarkov_b (cert : WitnessFiniteSquareCert) (r : ℕ) :
    ∃ B : ℝ, B < C_TD ∧
      ∀ (κ : MarkovKernel r) (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π),
        (markovStationaryProcess κ π hπ).statRate ≤ B := by
  by_contra hno
  push_neg at hno
  -- For each `k : ℕ`, pick `(κ_k, π_k)` with `statRate > C_TD - 1 / (k + 1)`.
  have hex : ∀ k : ℕ, ∃ pq ∈ markovManifold r,
      ∀ n : ℕ, C_TD - 1 / ((k + 1 : ℕ) : ℝ) <
        rawOutEntropy (n + 1) pq.1 pq.2 / ((n + 1 : ℕ) : ℝ) - rawMismatchRate pq.1 pq.2 := by
    intro k
    have hlt : C_TD - 1 / ((k + 1 : ℕ) : ℝ) < C_TD := by
      have : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨κ, π, hπ, hrate⟩ := hno (C_TD - 1 / ((k + 1 : ℕ) : ℝ)) hlt
    refine ⟨(κ.probOne, π.pmf), ⟨fun c => ⟨κ.nonneg c, κ.le_one c⟩, π.nonneg, π.sum_one, hπ⟩, ?_⟩
    intro n
    have hinf : (markovStationaryProcess κ π hπ).outEntropyRate ≤
        shannonEntropy ((markovStationaryProcess κ π hπ).outDist (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
      have hbdd : BddBelow (Set.range fun j : ℕ =>
          shannonEntropy ((markovStationaryProcess κ π hπ).outDist (j + 1)) / ((j + 1 : ℕ) : ℝ)) :=
        ⟨0, by rintro _ ⟨j, rfl⟩; exact (markovStationaryProcess κ π hπ).outEntropy_div_nonneg j⟩
      exact ciInf_le hbdd n
    have hmis : (markovStationaryProcess κ π hπ).mismatchRate = jointMismatchRate κ π :=
      markovStationaryProcess_mismatchRate κ π hπ
    have hout : shannonEntropy ((markovStationaryProcess κ π hπ).outDist (n + 1)) =
        rawOutEntropy (n + 1) κ.probOne π.pmf := by
      rw [rawOutEntropy_eq]; rfl
    unfold StationaryJointProcess.statRate at hrate
    rw [hmis] at hrate
    rw [hout] at hinf
    rw [rawMismatchRate_eq]
    linarith
  choose seq hseq_mem hseq_gt using hex
  -- By compactness of `markovManifold r`, extract a convergent subsequence `seq ∘ φ → pq*`.
  obtain ⟨pq_star, hpq_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (markovManifold_isCompact r).tendsto_subseq hseq_mem
  let κ_star : MarkovKernel r := ⟨pq_star.1, fun c => (hpq_mem.1 c).1, fun c => (hpq_mem.1 c).2⟩
  let π_star : ProbDist (JointState r) := ⟨pq_star.2, hpq_mem.2.1, hpq_mem.2.2.1⟩
  have hπ_star : IsJointStationary κ_star π_star := hpq_mem.2.2.2
  -- For every `n`, taking `k → ∞` gives `rawOutEntropy (n+1) / (n+1) - rawMismatchRate ≥ C_TD`.
  have hge_all : ∀ n : ℕ,
      C_TD ≤ shannonEntropy ((markovStationaryProcess κ_star π_star hπ_star).outDist (n + 1)) /
        ((n + 1 : ℕ) : ℝ) - jointMismatchRate κ_star π_star := by
    intro n
    have hcont : Continuous (fun pq : ((Fin r → Bool) → ℝ) × (JointState r → ℝ) =>
        rawOutEntropy (n + 1) pq.1 pq.2 / ((n + 1 : ℕ) : ℝ) - rawMismatchRate pq.1 pq.2) :=
      ((continuous_rawOutEntropy (n + 1)).div_const _).sub continuous_rawMismatchRate
    have hlim_rhs : Tendsto (fun k : ℕ =>
        rawOutEntropy (n + 1) (seq (φ k)).1 (seq (φ k)).2 / ((n + 1 : ℕ) : ℝ) -
          rawMismatchRate (seq (φ k)).1 (seq (φ k)).2) atTop
        (nhds (rawOutEntropy (n + 1) pq_star.1 pq_star.2 / ((n + 1 : ℕ) : ℝ) -
          rawMismatchRate pq_star.1 pq_star.2)) :=
      (hcont.tendsto pq_star).comp hφ_tendsto
    have hlim_lhs : Tendsto (fun k : ℕ => C_TD - 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds C_TD) := by
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
      simpa using tendsto_const_nhds.sub hinv
    have hle_lim : C_TD ≤ rawOutEntropy (n + 1) pq_star.1 pq_star.2 / ((n + 1 : ℕ) : ℝ) -
        rawMismatchRate pq_star.1 pq_star.2 :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun k => le_of_lt (hseq_gt (φ k) n))
    have hout : shannonEntropy ((markovStationaryProcess κ_star π_star hπ_star).outDist (n + 1)) =
        rawOutEntropy (n + 1) pq_star.1 pq_star.2 :=
      (rawOutEntropy_eq κ_star π_star (n + 1)).symm
    rw [hout, ← rawMismatchRate_eq]; exact hle_lim
  -- Taking `⨅ n` yields `statRate ≥ C_TD`, contradicting Theorem 2(a)!
  have hstat_ge : C_TD ≤ (markovStationaryProcess κ_star π_star hπ_star).statRate := by
    unfold StationaryJointProcess.statRate
    rw [markovStationaryProcess_mismatchRate]
    have hinf_ge : C_TD + jointMismatchRate κ_star π_star ≤
        (markovStationaryProcess κ_star π_star hπ_star).outEntropyRate := by
      unfold StationaryJointProcess.outEntropyRate
      apply le_ciInf; intro n; linarith [hge_all n]
    linarith
  exact not_lt_of_ge hstat_ge (thm_nonmarkov_a cert κ_star π_star hπ_star)

/-- **Theorem 2(b) (`sSup` form)**:
`sup { R(X) : X is a stationary order-r Markov input } < C_TD` for every `r : ℕ`. -/
theorem thm_nonmarkov_b_sSup (cert : WitnessFiniteSquareCert) (r : ℕ) :
    sSup { R : ℝ | ∃ (κ : MarkovKernel r) (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π),
      R = (markovStationaryProcess κ π hπ).statRate } < C_TD := by
  obtain ⟨B, hB_lt, hB_le⟩ := thm_nonmarkov_b cert r
  have hne : { R : ℝ | ∃ (κ : MarkovKernel r) (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π),
      R = (markovStationaryProcess κ π hπ).statRate }.Nonempty :=
    ⟨(markovStationaryProcess (zeroMarkovKernel r) (zeroJointDist r) (zeroJointDist_stationary r)).statRate,
      zeroMarkovKernel r, zeroJointDist r, zeroJointDist_stationary r, rfl⟩
  have hle : sSup { R : ℝ | ∃ (κ : MarkovKernel r) (π : ProbDist (JointState r)) (hπ : IsJointStationary κ π),
      R = (markovStationaryProcess κ π hπ).statRate } ≤ B := by
    refine csSup_le hne ?_
    rintro _ ⟨κ, π, hπ, rfl⟩
    exact hB_le κ π hπ
  linarith

/-! ### 3. Arbitrary Initial Distribution and Theorem 2(c) -/

/-- Input distribution of length `n` generated by an order-`r` Markov kernel `κ`
from an arbitrary initial context distribution `π₀`. -/
noncomputable def markovInitInputDist {r : ℕ} (κ : MarkovKernel r)
    (π₀ : ProbDist (Fin r → Bool)) (n : ℕ) : ProbDist (Fin n → Bool) where
  pmf x := ∑ c₀ : Fin r → Bool, π₀.pmf c₀ * markovInputProb κ c₀ x
  nonneg x := Finset.sum_nonneg fun c₀ _ => mul_nonneg (π₀.nonneg c₀) (markovInputProb_nonneg κ c₀ x)
  sum_one := by
    rw [Finset.sum_comm]
    trans (∑ c₀ : Fin r → Bool, π₀.pmf c₀ * ∑ x : Fin n → Bool, markovInputProb κ c₀ x)
    · refine Finset.sum_congr rfl fun c₀ _ => by rw [Finset.mul_sum]
    · simp_rw [markovInputProb_sum, mul_one]; exact π₀.sum_one

/-- Time-`t` joint state distribution `Law(Γ_t, S_t)` starting from `(π₀, s₀)`. -/
noncomputable def jointStateDist {r : ℕ} (κ : MarkovKernel r)
    (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) : ℕ → ProbDist (JointState r)
  | 0 =>
    { pmf := fun z => if z.2 = s₀ then π₀.pmf z.1 else 0
      nonneg := fun z => by split_ifs; exact π₀.nonneg z.1; exact le_rfl
      sum_one := by
        rw [Fintype.sum_prod_type]
        trans (∑ c : Fin r → Bool, π₀.pmf c)
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single s₀]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact π₀.sum_one }
  | t + 1 =>
    { pmf := fun z' => ∑ z : JointState r, (jointStateDist κ π₀ s₀ t).pmf z * jointStepProb κ z z'
      nonneg := fun z' => Finset.sum_nonneg fun z _ =>
        mul_nonneg ((jointStateDist κ π₀ s₀ t).nonneg z) (jointStepProb_nonneg κ z z')
      sum_one := by
        rw [Finset.sum_comm]
        trans (∑ z : JointState r, (jointStateDist κ π₀ s₀ t).pmf z * ∑ z' : JointState r, jointStepProb κ z z')
        · refine Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
        · simp_rw [jointStepProb_sum, mul_one]; exact (jointStateDist κ π₀ s₀ t).sum_one }

/-- Empirical average of `jointStateDist κ π₀ s₀ t` over `t ∈ {0, ..., n - 1}` (`n ≥ 1`). -/
noncomputable def empJointDist {r : ℕ} (κ : MarkovKernel r)
    (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) (n : ℕ) (hn : 1 ≤ n) :
    ProbDist (JointState r) where
  pmf z := (∑ t ∈ Finset.range n, (jointStateDist κ π₀ s₀ t).pmf z) / (n : ℝ)
  nonneg z := div_nonneg (Finset.sum_nonneg fun t _ => (jointStateDist κ π₀ s₀ t).nonneg z) (Nat.cast_nonneg n)
  sum_one := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [(jointStateDist κ π₀ s₀ _).sum_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))

/-- Telescoping stationarity defect of `empJointDist`: `|(π̄_n P)(z') - π̄_n(z')| ≤ 1 / n`. -/
lemma empJointDist_step_sub {r : ℕ} (κ : MarkovKernel r)
    (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) (n : ℕ) (hn : 1 ≤ n) (z' : JointState r) :
    |(∑ z : JointState r, (empJointDist κ π₀ s₀ n hn).pmf z * jointStepProb κ z z') -
      (empJointDist κ π₀ s₀ n hn).pmf z'| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : (∑ z : JointState r, (empJointDist κ π₀ s₀ n hn).pmf z * jointStepProb κ z z') =
      (∑ t ∈ Finset.range n, (jointStateDist κ π₀ s₀ (t + 1)).pmf z') / (n : ℝ) := by
    unfold empJointDist; dsimp only
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rw [hstep]
  unfold empJointDist; dsimp only
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun t => (jointStateDist κ π₀ s₀ t).pmf z') n]
  rw [abs_div, abs_of_pos hn_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
  have h0_nn : 0 ≤ (jointStateDist κ π₀ s₀ 0).pmf z' := (jointStateDist κ π₀ s₀ 0).nonneg z'
  have h0_le : (jointStateDist κ π₀ s₀ 0).pmf z' ≤ 1 := by
    calc (jointStateDist κ π₀ s₀ 0).pmf z' ≤ ∑ w, (jointStateDist κ π₀ s₀ 0).pmf w :=
          Finset.single_le_sum (fun w _ => (jointStateDist κ π₀ s₀ 0).nonneg w) (Finset.mem_univ z')
      _ = 1 := (jointStateDist κ π₀ s₀ 0).sum_one
  have hn_nn : 0 ≤ (jointStateDist κ π₀ s₀ n).pmf z' := (jointStateDist κ π₀ s₀ n).nonneg z'
  have hn_le : (jointStateDist κ π₀ s₀ n).pmf z' ≤ 1 := by
    calc (jointStateDist κ π₀ s₀ n).pmf z' ≤ ∑ w, (jointStateDist κ π₀ s₀ n).pmf w :=
          Finset.single_le_sum (fun w _ => (jointStateDist κ π₀ s₀ n).nonneg w) (Finset.mem_univ z')
      _ = 1 := (jointStateDist κ π₀ s₀ n).sum_one
  rw [abs_le]; constructor <;> linarith

/-- Explicit run representation of `jointStateDist κ π₀ s₀ t` over `t` steps. -/
lemma jointStateDist_eq_run {r : ℕ} (κ : MarkovKernel r)
    (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) (t : ℕ) (z : JointState r) :
    (jointStateDist κ π₀ s₀ t).pmf z =
      ∑ c₀ : Fin r → Bool, ∑ x : Fin t → Bool, ∑ c : Fin t → Bool,
        if (contextNat c₀ x t, stateAt s₀ x c ⟨t, Nat.lt_succ_self t⟩) = z then
          π₀.pmf c₀ * markovInputProb κ c₀ x * (coinDist t).pmf c
        else 0 := by
  induction t generalizing z with
  | zero =>
    unfold jointStateDist; dsimp only
    trans (∑ c₀ : Fin r → Bool, if (c₀, s₀) = z then π₀.pmf c₀ else 0)
    · rw [Finset.sum_eq_single z.1]
      · by_cases hs : z.2 = s₀
        · have heq : (z.1, s₀) = z := Prod.ext rfl hs.symm
          rw [if_pos hs, if_pos heq]
        · have hne : (z.1, s₀) ≠ z := fun h => hs (congrArg Prod.snd h).symm
          rw [if_neg hs, if_neg hne]
      · intro c₀ _ hne
        have : (c₀, s₀) ≠ z := fun h => hne (congrArg Prod.fst h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun c₀ _ => ?_
      have huniq : ∀ f : (Fin 0 → Bool) → ℝ, ∑ x : Fin 0 → Bool, f x = f Fin.elim0 := fun f => by
        rw [Finset.sum_eq_single Fin.elim0]
        · intro x _ hne; exact absurd (funext fun i => i.elim0) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [huniq, huniq]
      have h1 : contextNat c₀ Fin.elim0 0 = c₀ := rfl
      have h2 : stateAt s₀ Fin.elim0 Fin.elim0 ⟨0, Nat.lt_succ_self 0⟩ = s₀ := rfl
      have h3 : markovInputProb κ c₀ Fin.elim0 = 1 := by unfold markovInputProb; simp
      have h4 : (coinDist 0).pmf Fin.elim0 = 1 := by rw [coinDist_pmf]; norm_num
      rw [h1, h2, h3, h4, mul_one, mul_one]
  | succ t ih =>
    let eSnoc : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) :=
      { toFun := fun ⟨v, b⟩ i => if h : i.1 < t then v ⟨i.1, h⟩ else b
        invFun := fun x => (vecPrefix x (Nat.le_succ t), x (Fin.last t))
        left_inv := fun ⟨v, b⟩ => Prod.ext (by funext i; simp [vecPrefix, i.2]) (by simp [Fin.last])
        right_inv := fun x => by
          funext i; by_cases h : i.1 < t
          · simp [h, vecPrefix]
          · have hi : i = Fin.last t := Fin.ext (by simp; omega); simp [h, hi] }
    have hctx_pre : ∀ (c₀ : Fin r → Bool) (v : Fin t → Bool) (b : Bool) (k : ℕ), k ≤ t →
        contextNat c₀ (eSnoc (v, b)) k = contextNat c₀ v k := by
      intro c₀ v b k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        simp only [contextNat, show k < t + 1 by omega, show k < t by omega, ↓reduceDIte]
        rw [ihk (by omega)]
        simp [eSnoc, show k < t by omega]
    have hctx_last : ∀ (c₀ : Fin r → Bool) (v : Fin t → Bool) (b : Bool),
        contextNat c₀ (eSnoc (v, b)) (t + 1) = shiftContext (contextNat c₀ v t) b := by
      intro c₀ v b
      conv_lhs => unfold contextNat; simp only [show t < t + 1 by omega, ↓reduceDIte]
      rw [hctx_pre c₀ v b t le_rfl]
      simp [eSnoc]
    have hst_pre : ∀ (v c : Fin t → Bool) (bx bc : Bool) (k : ℕ) (hk : k ≤ t),
        stateAt s₀ (eSnoc (v, bx)) (eSnoc (c, bc)) ⟨k, by omega⟩ = stateAt s₀ v c ⟨k, by omega⟩ := by
      intro v c bx bc k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have h1 : stateAt s₀ (eSnoc (v, bx)) (eSnoc (c, bc)) ⟨k + 1, by omega⟩ =
            (trapdoorStep (stateAt s₀ (eSnoc (v, bx)) (eSnoc (c, bc)) ⟨k, by omega⟩)
              (eSnoc (v, bx) ⟨k, by omega⟩) (eSnoc (c, bc) ⟨k, by omega⟩)).2 :=
          stateAt_succ s₀ (eSnoc (v, bx)) (eSnoc (c, bc)) ⟨k, by omega⟩
        have h2 : stateAt s₀ v c ⟨k + 1, by omega⟩ =
            (trapdoorStep (stateAt s₀ v c ⟨k, by omega⟩) (v ⟨k, by omega⟩) (c ⟨k, by omega⟩)).2 :=
          stateAt_succ s₀ v c ⟨k, by omega⟩
        rw [h1, h2, ihk (by omega)]
        simp [eSnoc, show k < t by omega]
    have hst_last : ∀ (v c : Fin t → Bool) (bx bc : Bool),
        stateAt s₀ (eSnoc (v, bx)) (eSnoc (c, bc)) ⟨t + 1, Nat.lt_succ_self _⟩ =
          (trapdoorStep (stateAt s₀ v c ⟨t, Nat.lt_succ_self _⟩) bx bc).2 := by
      intro v c bx bc
      have h1 : stateAt s₀ (eSnoc (v, bx)) (eSnoc (c, bc)) ⟨t + 1, Nat.lt_succ_self _⟩ =
          (trapdoorStep (stateAt s₀ (eSnoc (v, bx)) (eSnoc (c, bc)) ⟨t, by omega⟩)
            (eSnoc (v, bx) ⟨t, by omega⟩) (eSnoc (c, bc) ⟨t, by omega⟩)).2 :=
        stateAt_succ s₀ (eSnoc (v, bx)) (eSnoc (c, bc)) ⟨t, Nat.lt_succ_self t⟩
      rw [h1, hst_pre v c bx bc t le_rfl]
      simp [eSnoc]
    have hmip_split : ∀ (c₀ : Fin r → Bool) (v : Fin t → Bool) (bx : Bool),
        markovInputProb κ c₀ (eSnoc (v, bx)) =
          markovInputProb κ c₀ v * κ.stepProb (contextNat c₀ v t) bx := by
      intro c₀ v bx
      unfold markovInputProb
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.val_castSucc, hctx_pre c₀ v bx i.1 (Nat.le_of_lt i.2)]
        simp [eSnoc, i.2]
      · rw [Fin.val_last, hctx_pre c₀ v bx t le_rfl]
        simp [eSnoc, Fin.last]
    have hcoin_split : ∀ (c : Fin t → Bool) (bc : Bool),
        (coinDist (t + 1)).pmf (eSnoc (c, bc)) = (coinDist t).pmf c * (1 / 2 : ℝ) := by
      intro c bc; rw [coinDist_pmf, coinDist_pmf, pow_succ]
    -- Expand LHS via `ih` and rewrite RHS via `eSnoc`!
    change (∑ w : JointState r, (jointStateDist κ π₀ s₀ t).pmf w * jointStepProb κ w z) = _
    simp_rw [ih]
    -- Collapse `∑ w, (if (ctx, st) = w then ... else 0) * jointStepProb κ w z`
    trans (∑ c₀ : Fin r → Bool, ∑ v : Fin t → Bool, ∑ c : Fin t → Bool,
        π₀.pmf c₀ * markovInputProb κ c₀ v * (coinDist t).pmf c *
          jointStepProb κ (contextNat c₀ v t, stateAt s₀ v c ⟨t, Nat.lt_succ_self t⟩) z)
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₀ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (contextNat c₀ v t, stateAt s₀ v c ⟨t, Nat.lt_succ_self t⟩)]
      · simp
      · intro w _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun c₀ _ => ?_
      rw [← Fintype.sum_equiv eSnoc _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hswap : (∑ bx : Bool, ∑ c' : Fin (t + 1) → Bool,
          if (contextNat c₀ (eSnoc (v, bx)) (t + 1), stateAt s₀ (eSnoc (v, bx)) c' ⟨t + 1, Nat.lt_succ_self _⟩) = z then
            π₀.pmf c₀ * markovInputProb κ c₀ (eSnoc (v, bx)) * (coinDist (t + 1)).pmf c'
          else 0) =
          ∑ c : Fin t → Bool, ∑ bx : Bool, ∑ bc : Bool,
            if (shiftContext (contextNat c₀ v t) bx, (trapdoorStep (stateAt s₀ v c ⟨t, Nat.lt_succ_self _⟩) bx bc).2) = z then
              π₀.pmf c₀ * markovInputProb κ c₀ v * (coinDist t).pmf c * (κ.stepProb (contextNat c₀ v t) bx * (1 / 2 : ℝ))
            else 0 := by
        trans (∑ bx : Bool, ∑ c : Fin t → Bool, ∑ bc : Bool,
            if (shiftContext (contextNat c₀ v t) bx, (trapdoorStep (stateAt s₀ v c ⟨t, Nat.lt_succ_self _⟩) bx bc).2) = z then
              π₀.pmf c₀ * markovInputProb κ c₀ v * (coinDist t).pmf c * (κ.stepProb (contextNat c₀ v t) bx * (1 / 2 : ℝ))
            else 0)
        · refine Finset.sum_congr rfl fun bx _ => ?_
          rw [← Fintype.sum_equiv eSnoc _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun bc _ => ?_
          rw [hctx_last, hst_last, hmip_split, hcoin_split]
          split_ifs <;> ring
        · rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold jointStepProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun bc _ => by split_ifs <;> ring

/-- Splitting `Fin (a + b) → Bool ≃ (Fin a → Bool) × (Fin b → Bool)`. -/
def vecSplitEquiv (a b : ℕ) : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun p i := if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  invFun x := (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨a + j.1, by omega⟩)
  left_inv p := Prod.ext (by funext i; simp [i.2]) (by funext j; simp)
  right_inv x := by
    funext i; by_cases h : i.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)

lemma contextNat_vecSplit_left {r a b : ℕ} (c₀ : Fin r → Bool)
    (u : Fin a → Bool) (v : Fin b → Bool) (k : ℕ) (hk : k ≤ a) :
    contextNat c₀ (vecSplitEquiv a b (u, v)) k = contextNat c₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [contextNat, show k < a + b by omega, show k < a by omega, ↓reduceDIte]
    rw [ih (by omega)]
    simp [vecSplitEquiv, show k < a by omega]

lemma contextNat_vecSplit_right {r a b : ℕ} (c₀ : Fin r → Bool)
    (u : Fin a → Bool) (v : Fin b → Bool) (k : ℕ) (hk : k ≤ b) :
    contextNat c₀ (vecSplitEquiv a b (u, v)) (a + k) = contextNat (contextNat c₀ u a) v k := by
  induction k with
  | zero => simp [contextNat_vecSplit_left c₀ u v a le_rfl, contextNat]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [contextNat, show a + k < a + b by omega, show k < b by omega, ↓reduceDIte]
    rw [ih (by omega)]
    simp [vecSplitEquiv]

lemma markovInputProb_vecSplit {r a b : ℕ} (κ : MarkovKernel r) (c₀ : Fin r → Bool)
    (u : Fin a → Bool) (v : Fin b → Bool) :
    markovInputProb κ c₀ (vecSplitEquiv a b (u, v)) =
      markovInputProb κ c₀ u * markovInputProb κ (contextNat c₀ u a) v := by
  unfold markovInputProb
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.val_castAdd, contextNat_vecSplit_left c₀ u v i.1 (Nat.le_of_lt i.2)]
    simp [vecSplitEquiv, i.2]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.val_natAdd, contextNat_vecSplit_right c₀ u v j.1 (Nat.le_of_lt j.2)]
    simp [vecSplitEquiv]

lemma stateAt_vecSplit_left {a b : ℕ} (s₀ : Bool)
    (u cu : Fin a → Bool) (v cv : Fin b → Bool) (k : ℕ) (hk : k ≤ a) :
    stateAt s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) ⟨k, by omega⟩ =
      stateAt s₀ u cu ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := stateAt_succ s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) ⟨k, by omega⟩
    have h2 := stateAt_succ s₀ u cu ⟨k, by omega⟩
    change stateAt s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) (Fin.succ ⟨k, by omega⟩) =
      stateAt s₀ u cu (Fin.succ ⟨k, by omega⟩)
    rw [h1, h2]
    change (trapdoorStep (stateAt s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) ⟨k, by omega⟩)
      (vecSplitEquiv a b (u, v) ⟨k, by omega⟩) (vecSplitEquiv a b (cu, cv) ⟨k, by omega⟩)).2 =
      (trapdoorStep (stateAt s₀ u cu ⟨k, by omega⟩) (u ⟨k, by omega⟩) (cu ⟨k, by omega⟩)).2
    rw [ih (by omega)]
    simp [vecSplitEquiv, show k < a by omega]

lemma stateAt_vecSplit_right {a b : ℕ} (s₀ : Bool)
    (u cu : Fin a → Bool) (v cv : Fin b → Bool) (k : ℕ) (hk : k ≤ b) :
    stateAt s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) ⟨a + k, by omega⟩ =
      stateAt (stateAt s₀ u cu ⟨a, Nat.lt_succ_self a⟩) v cv ⟨k, by omega⟩ := by
  induction k with
  | zero =>
    simpa using stateAt_vecSplit_left s₀ u cu v cv a le_rfl
  | succ k ih =>
    have h1 := stateAt_succ s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) ⟨a + k, by omega⟩
    have h2 := stateAt_succ (stateAt s₀ u cu ⟨a, Nat.lt_succ_self a⟩) v cv ⟨k, by omega⟩
    change stateAt s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) (Fin.succ ⟨a + k, by omega⟩) =
      stateAt (stateAt s₀ u cu ⟨a, Nat.lt_succ_self a⟩) v cv (Fin.succ ⟨k, by omega⟩)
    rw [h1, h2]
    change (trapdoorStep (stateAt s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) ⟨a + k, by omega⟩)
      (vecSplitEquiv a b (u, v) ⟨a + k, by omega⟩) (vecSplitEquiv a b (cu, cv) ⟨a + k, by omega⟩)).2 =
      (trapdoorStep (stateAt (stateAt s₀ u cu ⟨a, Nat.lt_succ_self a⟩) v cv ⟨k, by omega⟩)
        (v ⟨k, by omega⟩) (cv ⟨k, by omega⟩)).2
    rw [ih (by omega)]
    simp [vecSplitEquiv]

lemma trapdoorOut_vecSplit_right {a b : ℕ} (s₀ : Bool)
    (u cu : Fin a → Bool) (v cv : Fin b → Bool) (j : Fin b) :
    trapdoorOut s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) ⟨a + j.1, by omega⟩ =
      trapdoorOut (stateAt s₀ u cu ⟨a, Nat.lt_succ_self a⟩) v cv j := by
  unfold trapdoorOut
  have hst := stateAt_vecSplit_right s₀ u cu v cv j.1 (Nat.le_of_lt j.2)
  change (trapdoorStep (stateAt s₀ (vecSplitEquiv a b (u, v)) (vecSplitEquiv a b (cu, cv)) ⟨a + j.1, by omega⟩)
      (vecSplitEquiv a b (u, v) ⟨a + j.1, by omega⟩) (vecSplitEquiv a b (cu, cv) ⟨a + j.1, by omega⟩)).1 = _
  rw [hst]
  simp [vecSplitEquiv]; rfl

lemma coinDist_vecSplit {a b : ℕ} (cu : Fin a → Bool) (cv : Fin b → Bool) :
    (coinDist (a + b)).pmf (vecSplitEquiv a b (cu, cv)) =
      (coinDist a).pmf cu * (coinDist b).pmf cv := by
  rw [coinDist_pmf, coinDist_pmf, coinDist_pmf, pow_add]

/-- Marginal of the output window `Y_{t+1}^{t+m}` under `markovInitInputDist κ π₀ n`
equals `Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t) m)`. -/
lemma markov_out_window_marginal {r n t m : ℕ} (htm : t + m ≤ n)
    (κ : MarkovKernel r) (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) :
    ((channelJointDist s₀ (markovInitInputDist κ π₀ n)).snd).map (fun y => vecSlice y t htm) =
      Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t) m) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = (t + m) + d := ⟨n - (t + m), by omega⟩
  let eFull : ((Fin t → Bool) × (Fin m → Bool)) × (Fin d → Bool) ≃ (Fin ((t + m) + d) → Bool) :=
    ((vecSplitEquiv t m).prodCongr (Equiv.refl _)).trans (vecSplitEquiv (t + m) d)
  apply probDist_ext; intro y_m
  -- LHS: `∑ c₀, ∑ x, ∑ c, if vecSlice (trapdoorOut s₀ x c) t htm = y_m then ... else 0`
  have hLHS : (((channelJointDist s₀ (markovInitInputDist κ π₀ ((t + m) + d))).snd).map (fun y => vecSlice y t htm)).pmf y_m =
      ∑ c₀ : Fin r → Bool, ∑ x : Fin ((t + m) + d) → Bool, ∑ c : Fin ((t + m) + d) → Bool,
        if vecSlice (trapdoorOut s₀ x c) t htm = y_m then
          π₀.pmf c₀ * markovInputProb κ c₀ x * (coinDist ((t + m) + d)).pmf c
        else 0 := by
    simp only [ProbDist.map, ProbDist.snd, channelJointDist, ProbDist.prod]
    trans (∑ xc : (Fin ((t + m) + d) → Bool) × (Fin ((t + m) + d) → Bool),
        if vecSlice (trapdoorOut s₀ xc.1 xc.2) t htm = y_m then
          (markovInitInputDist κ π₀ ((t + m) + d)).pmf xc.1 * (coinDist ((t + m) + d)).pmf xc.2
        else 0)
    · trans (∑ xc : (Fin ((t + m) + d) → Bool) × (Fin ((t + m) + d) → Bool),
          ∑ y : Fin ((t + m) + d) → Bool, if vecSlice y t htm = y_m then
            ∑ x : Fin ((t + m) + d) → Bool,
              if (xc.1, trapdoorOut s₀ xc.1 xc.2) = (x, y) then
                (markovInitInputDist κ π₀ ((t + m) + d)).pmf xc.1 * (coinDist ((t + m) + d)).pmf xc.2
              else 0
          else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : vecSlice y t htm = y_m
        · simp only [hy, ↓reduceIte]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        · simp [hy]
      · refine Finset.sum_congr rfl fun xc _ => ?_
        rw [Finset.sum_eq_single (trapdoorOut s₀ xc.1 xc.2)]
        · by_cases hy : vecSlice (trapdoorOut s₀ xc.1 xc.2) t htm = y_m
          · simp only [hy, ↓reduceIte]
            rw [Finset.sum_eq_single xc.1]
            · simp
            · intro x _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hy]
        · intro y _ hne
          by_cases hy : vecSlice y t htm = y_m
          · simp only [hy, ↓reduceIte]
            apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hne]
          · simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type]
      unfold markovInitInputDist; dsimp only
      trans (∑ x : Fin ((t + m) + d) → Bool, ∑ c : Fin ((t + m) + d) → Bool, ∑ c₀ : Fin r → Bool,
          if vecSlice (trapdoorOut s₀ x c) t htm = y_m then
            π₀.pmf c₀ * markovInputProb κ c₀ x * (coinDist ((t + m) + d)).pmf c
          else 0)
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
        by_cases hy : vecSlice (trapdoorOut s₀ x c) t htm = y_m
        · simp only [hy, ↓reduceIte, Finset.sum_mul]
        · simp [hy]
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_comm
  -- RHS: `∑ z, ∑ xm, ∑ cm, if trapdoorOut z.2 xm cm = y_m then (jointStateDist t).pmf z * markovInputProb κ z.1 xm * coinDist cm else 0`
  have hRHS : (Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t) m)).pmf y_m =
      ∑ z : JointState r, ∑ xm : Fin m → Bool, ∑ cm : Fin m → Bool,
        if trapdoorOut z.2 xm cm = y_m then
          (jointStateDist κ π₀ s₀ t).pmf z * markovInputProb κ z.1 xm * (coinDist m).pmf cm
        else 0 := by
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod markovNu; dsimp only
    trans (∑ bxc : (Bool × (Fin m → Bool)) × (Fin m → Bool),
        if trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y_m then
          (∑ c : Fin r → Bool, (jointStateDist κ π₀ s₀ t).pmf (c, bxc.1.1) * markovInputProb κ c bxc.1.2) *
            (coinDist m).pmf bxc.2
        else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bxc _ => ?_
      rw [Finset.sum_eq_single bxc.1]
      · by_cases hy : trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y_m <;> simp [hy]
      · intro bx _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      trans (∑ s : Bool, ∑ xm : Fin m → Bool, ∑ cm : Fin m → Bool, ∑ c : Fin r → Bool,
          if trapdoorOut s xm cm = y_m then
            (jointStateDist κ π₀ s₀ t).pmf (c, s) * markovInputProb κ c xm * (coinDist m).pmf cm
          else 0)
      · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun xm _ => Finset.sum_congr rfl fun cm _ => ?_
        by_cases hy : trapdoorOut s xm cm = y_m
        · simp only [hy, ↓reduceIte, Finset.sum_mul]
        · simp [hy]
      · rw [Fintype.sum_prod_type]
        conv_rhs => arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s; arg 2; ext cm; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s; arg 2; ext xm; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
  rw [hLHS, hRHS]
  -- Simplify RHS by substituting `jointStateDist_eq_run`!
  simp_rw [jointStateDist_eq_run]
  -- Reindex LHS via `eFull`, sum out the suffix `Fin d → Bool`, and match!
  have hRHS_expand : (∑ z : JointState r, ∑ xm : Fin m → Bool, ∑ cm : Fin m → Bool,
      if trapdoorOut z.2 xm cm = y_m then
        (∑ c₀ : Fin r → Bool, ∑ xt : Fin t → Bool, ∑ ct : Fin t → Bool,
          if (contextNat c₀ xt t, stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) = z then
            π₀.pmf c₀ * markovInputProb κ c₀ xt * (coinDist t).pmf ct
          else 0) * markovInputProb κ z.1 xm * (coinDist m).pmf cm
      else 0) =
      ∑ c₀ : Fin r → Bool, ∑ xt : Fin t → Bool, ∑ xm : Fin m → Bool, ∑ ct : Fin t → Bool, ∑ cm : Fin m → Bool,
        if trapdoorOut (stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) xm cm = y_m then
          (π₀.pmf c₀ * markovInputProb κ c₀ xt * markovInputProb κ (contextNat c₀ xt t) xm) *
            ((coinDist t).pmf ct * (coinDist m).pmf cm)
        else 0 := by
    trans (∑ c₀ : Fin r → Bool, ∑ xt : Fin t → Bool, ∑ ct : Fin t → Bool,
        ∑ xm : Fin m → Bool, ∑ cm : Fin m → Bool,
          if trapdoorOut (stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) xm cm = y_m then
            (π₀.pmf c₀ * markovInputProb κ c₀ xt * markovInputProb κ (contextNat c₀ xt t) xm) *
              ((coinDist t).pmf ct * (coinDist m).pmf cm)
          else 0)
    · trans (∑ z : JointState r, ∑ c₀ : Fin r → Bool, ∑ xt : Fin t → Bool, ∑ ct : Fin t → Bool,
          ∑ xm : Fin m → Bool, ∑ cm : Fin m → Bool,
            if (contextNat c₀ xt t, stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) = z ∧
               trapdoorOut z.2 xm cm = y_m then
              (π₀.pmf c₀ * markovInputProb κ c₀ xt * markovInputProb κ z.1 xm) *
                ((coinDist t).pmf ct * (coinDist m).pmf cm)
            else 0)
      · refine Finset.sum_congr rfl fun z _ => ?_
        trans (∑ xm : Fin m → Bool, ∑ cm : Fin m → Bool, ∑ c₀ : Fin r → Bool, ∑ xt : Fin t → Bool, ∑ ct : Fin t → Bool,
            if (contextNat c₀ xt t, stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) = z ∧
               trapdoorOut z.2 xm cm = y_m then
              (π₀.pmf c₀ * markovInputProb κ c₀ xt * markovInputProb κ z.1 xm) *
                ((coinDist t).pmf ct * (coinDist m).pmf cm)
            else 0)
        · refine Finset.sum_congr rfl fun xm _ => Finset.sum_congr rfl fun cm _ => ?_
          by_cases hy : trapdoorOut z.2 xm cm = y_m
          · simp only [hy, ↓reduceIte, and_true, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun xt _ =>
              Finset.sum_congr rfl fun ct _ => by split_ifs <;> ring
          · simp [hy]
        · -- Swap `(xm, cm)` past `(c₀, xt, ct)`
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext cm; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₀ _ => ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext cm; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xt _ => ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext cm; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ct _ => Finset.sum_comm
      · -- Collapse `∑ z`
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xt _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ct _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xm _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cm _ => ?_
        rw [Finset.sum_eq_single (contextNat c₀ xt t, stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩)]
        · simp
        · intro z _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun xt _ => Finset.sum_comm
  rw [hRHS_expand]
  -- Now reindex LHS using `eFull`!
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  rw [← Fintype.sum_equiv eFull _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcast_slice : ∀ (xt ct : Fin t → Bool) (xm cm : Fin m → Bool) (xd cd : Fin d → Bool),
      vecSlice (trapdoorOut s₀ (eFull ((xt, xm), xd)) (eFull ((ct, cm), cd))) t htm =
        trapdoorOut (stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) xm cm := by
    intro xt ct xm cm xd cd
    funext j
    unfold vecSlice eFull
    dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    have hlt : t + j.1 < t + m := by omega
    have hst1 : stateAt s₀ (vecSplitEquiv (t + m) d (vecSplitEquiv t m (xt, xm), xd))
        (vecSplitEquiv (t + m) d (vecSplitEquiv t m (ct, cm), cd)) ⟨t + j.1, by omega⟩ =
        stateAt s₀ (vecSplitEquiv t m (xt, xm)) (vecSplitEquiv t m (ct, cm)) ⟨t + j.1, by omega⟩ :=
      stateAt_vecSplit_left s₀ _ _ _ _ (t + j.1) (by omega)
    have hleft_x : vecSplitEquiv (t + m) d (vecSplitEquiv t m (xt, xm), xd) ⟨t + j.1, by omega⟩ =
        vecSplitEquiv t m (xt, xm) ⟨t + j.1, hlt⟩ := by
      simp [vecSplitEquiv, hlt]
    have hleft_c : vecSplitEquiv (t + m) d (vecSplitEquiv t m (ct, cm), cd) ⟨t + j.1, by omega⟩ =
        vecSplitEquiv t m (ct, cm) ⟨t + j.1, hlt⟩ := by
      simp [vecSplitEquiv, hlt]
    have hres := trapdoorOut_vecSplit_right s₀ xt ct xm cm j
    unfold trapdoorOut at hres ⊢
    change (trapdoorStep (stateAt s₀ (vecSplitEquiv (t + m) d (vecSplitEquiv t m (xt, xm), xd))
        (vecSplitEquiv (t + m) d (vecSplitEquiv t m (ct, cm), cd)) ⟨t + j.1, by omega⟩)
        (vecSplitEquiv (t + m) d (vecSplitEquiv t m (xt, xm), xd) ⟨t + j.1, by omega⟩)
        (vecSplitEquiv (t + m) d (vecSplitEquiv t m (ct, cm), cd) ⟨t + j.1, by omega⟩)).1 = _
    rw [hst1, hleft_x, hleft_c]
    exact hres
  refine Finset.sum_congr rfl fun xt _ => Finset.sum_congr rfl fun xm _ => ?_
  trans (∑ xd : Fin d → Bool, ∑ ct : Fin t → Bool, ∑ cm : Fin m → Bool, ∑ cd : Fin d → Bool,
      if trapdoorOut (stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) xm cm = y_m then
        (π₀.pmf c₀ * markovInputProb κ c₀ xt * markovInputProb κ (contextNat c₀ xt t) xm) *
          ((coinDist t).pmf ct * (coinDist m).pmf cm) *
          (markovInputProb κ (contextNat (contextNat c₀ xt t) xm m) xd * (coinDist d).pmf cd)
      else 0)
  · refine Finset.sum_congr rfl fun xd _ => ?_
    rw [← Fintype.sum_equiv eFull _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ct _ => Finset.sum_congr rfl fun cm _ => Finset.sum_congr rfl fun cd _ => ?_
    rw [hcast_slice]
    have hmip : markovInputProb κ c₀ (eFull ((xt, xm), xd)) =
        markovInputProb κ c₀ xt * markovInputProb κ (contextNat c₀ xt t) xm *
          markovInputProb κ (contextNat (contextNat c₀ xt t) xm m) xd := by
      change markovInputProb κ c₀ (vecSplitEquiv (t + m) d (vecSplitEquiv t m (xt, xm), xd)) = _
      rw [markovInputProb_vecSplit, markovInputProb_vecSplit, contextNat_vecSplit_right c₀ xt xm m le_rfl]
    have hcoin : (coinDist ((t + m) + d)).pmf (eFull ((ct, cm), cd)) =
        (coinDist t).pmf ct * (coinDist m).pmf cm * (coinDist d).pmf cd := by
      change (coinDist ((t + m) + d)).pmf (vecSplitEquiv (t + m) d (vecSplitEquiv t m (ct, cm), cd)) = _
      rw [coinDist_vecSplit, coinDist_vecSplit]
    rw [hmip, hcoin]
    split_ifs <;> ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ct _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cm _ => ?_
    by_cases hy : trapdoorOut (stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) xm cm = y_m
    · simp only [hy, ↓reduceIte]
      trans ((π₀.pmf c₀ * markovInputProb κ c₀ xt * markovInputProb κ (contextNat c₀ xt t) xm) *
          ((coinDist t).pmf ct * (coinDist m).pmf cm) *
          (∑ xd : Fin d → Bool, markovInputProb κ (contextNat (contextNat c₀ xt t) xm m) xd *
            ∑ cd : Fin d → Bool, (coinDist d).pmf cd))
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xd _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      · simp_rw [(coinDist d).sum_one, mul_one]
        rw [markovInputProb_sum, mul_one]
    · simp [hy]

/-- Exact single-time mismatch identity for `n = (t + 1) + d`. -/
lemma markov_mismatch_at_time_split {r t d : ℕ}
    (κ : MarkovKernel r) (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) :
    (∑ x : Fin ((t + 1) + d) → Bool, (markovInitInputDist κ π₀ ((t + 1) + d)).pmf x *
      ∑ c : Fin ((t + 1) + d) → Bool, (coinDist ((t + 1) + d)).pmf c *
        if stateAt s₀ x c ⟨t, by omega⟩ ≠ x ⟨t, by omega⟩ then 1 else 0) =
    jointMismatchRate κ (jointStateDist κ π₀ s₀ t) := by
  let eFull : ((Fin t → Bool) × (Fin 1 → Bool)) × (Fin d → Bool) ≃ (Fin ((t + 1) + d) → Bool) :=
    ((vecSplitEquiv t 1).prodCongr (Equiv.refl _)).trans (vecSplitEquiv (t + 1) d)
  unfold markovInitInputDist; dsimp only
  trans (∑ c₀ : Fin r → Bool, ∑ x : Fin ((t + 1) + d) → Bool, ∑ c : Fin ((t + 1) + d) → Bool,
      if stateAt s₀ x c ⟨t, by omega⟩ ≠ x ⟨t, by omega⟩ then
        π₀.pmf c₀ * markovInputProb κ c₀ x * (coinDist ((t + 1) + d)).pmf c
      else 0)
  · trans (∑ x : Fin ((t + 1) + d) → Bool, ∑ c : Fin ((t + 1) + d) → Bool, ∑ c₀ : Fin r → Bool,
        if stateAt s₀ x c ⟨t, by omega⟩ ≠ x ⟨t, by omega⟩ then
          π₀.pmf c₀ * markovInputProb κ c₀ x * (coinDist ((t + 1) + d)).pmf c
        else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₀ _ => by split_ifs <;> ring
    · rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_comm
  · have hcast_cond : ∀ (xt ct : Fin t → Bool) (x1 c1 : Fin 1 → Bool) (xd cd : Fin d → Bool),
        (stateAt s₀ (eFull ((xt, x1), xd)) (eFull ((ct, c1), cd)) ⟨t, by omega⟩ ≠
          eFull ((xt, x1), xd) ⟨t, by omega⟩) ↔
        (stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩ ≠ x1 0) := by
      intro xt ct x1 c1 xd cd
      have hst1 : stateAt s₀ (eFull ((xt, x1), xd)) (eFull ((ct, c1), cd)) ⟨t, by omega⟩ =
          stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩ := by
        change stateAt s₀ (vecSplitEquiv (t + 1) d (vecSplitEquiv t 1 (xt, x1), xd))
          (vecSplitEquiv (t + 1) d (vecSplitEquiv t 1 (ct, c1), cd)) ⟨t, by omega⟩ = _
        exact (stateAt_vecSplit_left s₀ _ _ xd cd t (by omega)).trans
          (stateAt_vecSplit_left s₀ xt ct x1 c1 t le_rfl)
      have hx1 : eFull ((xt, x1), xd) ⟨t, by omega⟩ = x1 0 := by
        change vecSplitEquiv (t + 1) d (vecSplitEquiv t 1 (xt, x1), xd) ⟨t, by omega⟩ = x1 0
        have h1 : vecSplitEquiv (t + 1) d (vecSplitEquiv t 1 (xt, x1), xd) ⟨t, by omega⟩ =
            vecSplitEquiv t 1 (xt, x1) ⟨t, by omega⟩ := by
          simp [vecSplitEquiv, show t < t + 1 by omega]
        rw [h1]
        simp [vecSplitEquiv]
      rw [hst1, hx1]
    trans (∑ c₀ : Fin r → Bool, ∑ xt : Fin t → Bool, ∑ ct : Fin t → Bool,
        π₀.pmf c₀ * markovInputProb κ c₀ xt * (coinDist t).pmf ct *
          κ.stepProb (contextNat c₀ xt t) (!(stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩)))
    · refine Finset.sum_congr rfl fun c₀ _ => ?_
      rw [← Fintype.sum_equiv eFull _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xt _ => ?_
      trans (∑ x1 : Fin 1 → Bool, ∑ xd : Fin d → Bool, ∑ ct : Fin t → Bool, ∑ c1 : Fin 1 → Bool, ∑ cd : Fin d → Bool,
          if stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩ ≠ x1 0 then
            (π₀.pmf c₀ * markovInputProb κ c₀ xt * (coinDist t).pmf ct) *
              (κ.stepProb (contextNat c₀ xt t) (x1 0) * (coinDist 1).pmf c1) *
              (markovInputProb κ (contextNat (contextNat c₀ xt t) x1 1) xd * (coinDist d).pmf cd)
          else 0)
      · refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun xd _ => ?_
        rw [← Fintype.sum_equiv eFull _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ct _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun cd _ => ?_
        have hmip : markovInputProb κ c₀ (eFull ((xt, x1), xd)) =
            markovInputProb κ c₀ xt * κ.stepProb (contextNat c₀ xt t) (x1 0) *
              markovInputProb κ (contextNat (contextNat c₀ xt t) x1 1) xd := by
          change markovInputProb κ c₀ (vecSplitEquiv (t + 1) d (vecSplitEquiv t 1 (xt, x1), xd)) = _
          rw [markovInputProb_vecSplit, markovInputProb_vecSplit, contextNat_vecSplit_right c₀ xt x1 1 le_rfl]
          have h1 : markovInputProb κ (contextNat c₀ xt t) x1 = κ.stepProb (contextNat c₀ xt t) (x1 0) := by
            unfold markovInputProb; simp [contextNat]
          rw [h1]
        have hcoin : (coinDist ((t + 1) + d)).pmf (eFull ((ct, c1), cd)) =
            (coinDist t).pmf ct * (coinDist 1).pmf c1 * (coinDist d).pmf cd := by
          change (coinDist ((t + 1) + d)).pmf (vecSplitEquiv (t + 1) d (vecSplitEquiv t 1 (ct, c1), cd)) = _
          rw [coinDist_vecSplit, coinDist_vecSplit]
        by_cases hc : stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩ ≠ x1 0
        · rw [if_pos ((hcast_cond xt ct x1 c1 xd cd).mpr hc), if_pos hc, hmip, hcoin]; ring
        · rw [if_neg (fun h => hc ((hcast_cond xt ct x1 c1 xd cd).mp h)), if_neg hc]
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext xd; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ct _ => ?_
        let e1 : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ => b, invFun := fun v => v 0,
            left_inv := fun _ => rfl, right_inv := fun v => funext fun i => by fin_cases i; rfl }
        rw [Finset.sum_comm]
        rw [← Fintype.sum_equiv e1 _ _ (fun _ => rfl)]
        rw [Finset.sum_eq_single (!(stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩))]
        · have hne : stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩ ≠ !(stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) := by
            cases stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩ <;> decide
          simp only [e1, Equiv.coe_fn_mk, hne, ↓reduceIte]
          trans (π₀.pmf c₀ * markovInputProb κ c₀ xt * (coinDist t).pmf ct *
              κ.stepProb (contextNat c₀ xt t) (!(stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩)) *
              (∑ xd : Fin d → Bool, markovInputProb κ (contextNat (contextNat c₀ xt t) (fun _ : Fin 1 => !(stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩)) 1) xd *
                (∑ c1 : Fin 1 → Bool, (coinDist 1).pmf c1 *
                  ∑ cd : Fin d → Bool, (coinDist d).pmf cd)))
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xd _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c1 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun cd _ => by rw [if_pos hne]; ring
          · simp_rw [(coinDist d).sum_one, mul_one, (coinDist 1).sum_one, mul_one]
            rw [markovInputProb_sum, mul_one]
        · intro b _ hne
          have heq : stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩ = b := by
            cases h1 : stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩ <;> cases b <;> simp_all
          apply Finset.sum_eq_zero; intro xd _
          apply Finset.sum_eq_zero; intro c1 _
          apply Finset.sum_eq_zero; intro cd _
          simp [e1, heq]
        · intro h; exact absurd (Finset.mem_univ _) h
    · unfold jointMismatchRate
      simp_rw [jointStateDist_eq_run]
      trans (∑ z : JointState r, ∑ c₀ : Fin r → Bool, ∑ xt : Fin t → Bool, ∑ ct : Fin t → Bool,
          (if (contextNat c₀ xt t, stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩) = z then
            π₀.pmf c₀ * markovInputProb κ c₀ xt * (coinDist t).pmf ct
          else 0) * κ.stepProb z.1 (!z.2))
      · symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xt _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ct _ => ?_
        rw [Finset.sum_eq_single (contextNat c₀ xt t, stateAt s₀ xt ct ⟨t, Nat.lt_succ_self t⟩)]
        · simp
        · intro z _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₀ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun xt _ => by rw [Finset.sum_mul]

/-- Exact mismatch identity for arbitrary initial distribution:
`H(Y^n | X^n) = n * jointMismatchRate κ (empJointDist κ π₀ s₀ n hn)`. -/
lemma markov_condEntropy_eq_emp_mismatch {r n : ℕ} (hn : 1 ≤ n)
    (κ : MarkovKernel r) (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) :
    condEntropy ((channelJointDist s₀ (markovInitInputDist κ π₀ n)).map Prod.swap) =
      (n : ℝ) * jointMismatchRate κ (empJointDist κ π₀ s₀ n hn) := by
  rw [lemma_belief_inputLaw s₀ (markovInitInputDist κ π₀ n)]
  have hbelief_term : ∀ (x : Fin n → Bool) (t : Fin n),
      |boolToReal (x t) - belief s₀ x t.castSucc| =
        ∑ c : Fin n → Bool, (coinDist n).pmf c * if stateAt s₀ x c t.castSucc ≠ x t then 1 else 0 := by
    intro x t
    have hb := (lemma_belief_prob s₀ x t.castSucc).symm
    have hb0 : 0 ≤ belief s₀ x t.castSucc := by
      rw [hb]; exact Finset.sum_nonneg fun c _ => by split_ifs; exact (coinDist n).nonneg c; exact le_rfl
    have hb1 : belief s₀ x t.castSucc ≤ 1 := by
      rw [hb]
      calc ∑ c : Fin n → Bool, (if stateAt s₀ x c t.castSucc = true then (coinDist n).pmf c else 0)
          ≤ ∑ c : Fin n → Bool, (coinDist n).pmf c :=
            Finset.sum_le_sum fun c _ => by split_ifs; exact le_rfl; exact (coinDist n).nonneg c
        _ = 1 := (coinDist n).sum_one
    cases hxt : x t
    · simp only [boolToReal, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hb0]
      rw [hb]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases stateAt s₀ x c t.castSucc <;> simp
    · simp only [boolToReal, ↓reduceIte, abs_of_nonneg (show 0 ≤ 1 - belief s₀ x t.castSucc by linarith)]
      conv_lhs => rw [← (coinDist n).sum_one]
      rw [hb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases stateAt s₀ x c t.castSucc <;> simp
  simp_rw [hbelief_term]
  have hterm_gen : ∀ (n' t' : ℕ) (ht' : t' < n'),
      (∑ x : Fin n' → Bool, (markovInitInputDist κ π₀ n').pmf x *
        ∑ c : Fin n' → Bool, (coinDist n').pmf c *
          if stateAt s₀ x c ⟨t', by omega⟩ ≠ x ⟨t', ht'⟩ then 1 else 0) =
      jointMismatchRate κ (jointStateDist κ π₀ s₀ t') := by
    intro n' t' ht'
    obtain ⟨d, rfl⟩ : ∃ d, n' = (t' + 1) + d := ⟨n' - (t' + 1), by omega⟩
    exact markov_mismatch_at_time_split κ π₀ s₀
  have hterm : ∀ t : Fin n,
      (∑ x : Fin n → Bool, (markovInitInputDist κ π₀ n).pmf x *
        ∑ c : Fin n → Bool, (coinDist n).pmf c * if stateAt s₀ x c t.castSucc ≠ x t then 1 else 0) =
      jointMismatchRate κ (jointStateDist κ π₀ s₀ t.1) := fun t =>
    hterm_gen n t.1 t.2
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun t => jointMismatchRate κ (jointStateDist κ π₀ s₀ t)) n]
  unfold jointMismatchRate empJointDist; dsimp only
  rw [Finset.mul_sum]
  trans (∑ z : JointState r, (∑ t ∈ Finset.range n, (jointStateDist κ π₀ s₀ t).pmf z) * κ.stepProb z.1 (!z.2))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
  · refine Finset.sum_congr rfl fun z _ => ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]

/-- Chain rule + conditioning reduces entropy for any `n`-bit output distribution `Y` and window `2 ≤ m ≤ n`. -/
lemma shannonEntropy_vec_le_window_sum {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (Y : ProbDist (Fin n → Bool)) :
    shannonEntropy Y ≤ ((m - 1 : ℕ) : ℝ) +
      ∑ t : Fin (n - m + 1),
        (shannonEntropy (Y.map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n))) -
         shannonEntropy ((Y.map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n))).map vecInit)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases htm : m ≤ n
    · have hstep := entropy_prefix_step_le_slice (hk := (by omega : 1 ≤ m))
        Y (n + 1 - m) (by omega : (n + 1 - m) + m ≤ n + 1)
      have hpref1 : shannonEntropy (Y.map (fun y => vecPrefix y (by omega : (n + 1 - m) + m ≤ n + 1))) =
          shannonEntropy Y := by
        let e1 : (Fin (n + 1) → Bool) ≃ (Fin ((n + 1 - m) + m) → Bool) :=
          Equiv.arrowCongr (finCongr (by omega : n + 1 = (n + 1 - m) + m)) (Equiv.refl Bool)
        have hmap : Y.map (fun y => vecPrefix y (by omega : (n + 1 - m) + m ≤ n + 1)) = Y.map e1 := by
          congr 1
        rw [hmap, shannonEntropy_map_equiv]
      have hpref0 : shannonEntropy (Y.map (fun y => vecPrefix y (by omega : (n + 1 - m) + m - 1 ≤ n + 1))) =
          shannonEntropy (Y.map vecInit) := by
        let e0 : (Fin n → Bool) ≃ (Fin ((n + 1 - m) + m - 1) → Bool) :=
          Equiv.arrowCongr (finCongr (by omega : n = (n + 1 - m) + m - 1)) (Equiv.refl Bool)
        have hmap : Y.map (fun y => vecPrefix y (by omega : (n + 1 - m) + m - 1 ≤ n + 1)) =
            (Y.map vecInit).map e0 := by
          rw [map_comp_eq]; congr 1
        rw [hmap, shannonEntropy_map_equiv]
      rw [hpref1, hpref0] at hstep
      have hih := ih htm (Y.map vecInit)
      -- Split `∑ t : Fin (n + 1 - m + 1)` into `Fin (n - m + 1)` plus the last index `n + 1 - m`!
      have hsum_eq : (∑ t : Fin (n + 1 - m + 1),
          (shannonEntropy (Y.map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n + 1))) -
           shannonEntropy ((Y.map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n + 1))).map vecInit))) =
          (∑ t : Fin (n - m + 1),
            (shannonEntropy ((Y.map vecInit).map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n))) -
             shannonEntropy (((Y.map vecInit).map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n))).map vecInit))) +
          (shannonEntropy (Y.map (fun y => vecSlice y (n + 1 - m) (by omega : (n + 1 - m) + m ≤ n + 1))) -
           shannonEntropy ((Y.map (fun y => vecSlice y (n + 1 - m) (by omega : (n + 1 - m) + m ≤ n + 1))).map vecInit)) := by
        have hlen : n + 1 - m + 1 = (n - m + 1) + 1 := by omega
        let eF : Fin ((n - m + 1) + 1) ≃ Fin (n + 1 - m + 1) := finCongr hlen.symm
        rw [← Fintype.sum_equiv eF _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hslice : Y.map (fun y => vecSlice y (eF t.castSucc).1 (by omega)) =
              (Y.map vecInit).map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n)) := by
            rw [map_comp_eq]; congr 1
          rw [hslice]
        · have hlast : (eF (Fin.last (n - m + 1))).1 = n + 1 - m := by simp [eF]
          have hslice : Y.map (fun y => vecSlice y (eF (Fin.last (n - m + 1))).1 (by omega)) =
              Y.map (fun y => vecSlice y (n + 1 - m) (by omega : (n + 1 - m) + m ≤ n + 1)) := by
            congr 1; funext y i; simp only [vecSlice, hlast]
          rw [hslice]
      rw [hsum_eq]; linarith
    · have hnm : n + 1 = m := by omega
      have hcard : n + 1 - m + 1 = 1 := by omega
      have hsum1 : (∑ t : Fin (n + 1 - m + 1),
          (shannonEntropy (Y.map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n + 1))) -
           shannonEntropy ((Y.map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ n + 1))).map vecInit))) =
          shannonEntropy Y - shannonEntropy (Y.map (fun y => vecInit (vecSlice y 0 (by omega : 0 + m ≤ n + 1)))) := by
        let e1 : Fin 1 ≃ Fin (n + 1 - m + 1) := finCongr hcard.symm
        rw [← Fintype.sum_equiv e1 _ _ (fun _ => rfl), Fin.sum_univ_one]
        have h0 : (e1 0).1 = 0 := by simp [e1]
        let eEq : (Fin (n + 1) → Bool) ≃ (Fin m → Bool) :=
          Equiv.arrowCongr (finCongr hnm) (Equiv.refl Bool)
        have hY : Y.map (fun y => vecSlice y (e1 0).1 (by omega)) = Y.map eEq := by
          congr 1; funext y i
          change y ⟨(e1 0).1 + i.1, _⟩ = y ⟨i.1, _⟩
          congr 1; exact Fin.ext (by simp [h0])
        rw [hY, shannonEntropy_map_equiv]
        congr 1
        rw [map_comp_eq]
        congr 1; congr 1; funext y i
        change y ⟨i.1, _⟩ = y ⟨0 + i.1, _⟩
        congr 1; exact Fin.ext (by simp)
      rw [hsum1]
      have hle : shannonEntropy (Y.map (fun y => vecInit (vecSlice y 0 (by omega : 0 + m ≤ n + 1)))) ≤
          ((m - 1 : ℕ) : ℝ) := by
        calc shannonEntropy _ ≤ log2 (Fintype.card (Fin (m - 1) → Bool) : ℝ) := shannonEntropy_le_log2_card _
          _ = ((m - 1 : ℕ) : ℝ) := by
              rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
              unfold log2; rw [Real.log_pow]
              exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))
      linarith

/-- Concavity of conditional entropy `P ↦ H(Y_m | Y_1^{m-1})` under uniform averaging
over `K ≥ 1` distributions `P_t` on `Fin m → Bool`. -/
lemma condEntropy_concave_avg {K m : ℕ} (hK : 1 ≤ K) (P : Fin K → ProbDist (Fin m → Bool)) :
    let P_avg : ProbDist (Fin m → Bool) :=
      { pmf := fun y => (∑ t : Fin K, (P t).pmf y) / (K : ℝ)
        nonneg := fun y => div_nonneg (Finset.sum_nonneg fun t _ => (P t).nonneg y) (Nat.cast_nonneg K)
        sum_one := by
          rw [← Finset.sum_div, Finset.sum_comm]
          simp_rw [(P _).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact div_self (Nat.cast_ne_zero.mpr (by omega)) }
    (∑ t : Fin K, (shannonEntropy (P t) - shannonEntropy ((P t).map vecInit))) / (K : ℝ) ≤
      shannonEntropy P_avg - shannonEntropy (P_avg.map vecInit) := by
  intro P_avg
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Build joint distribution `J` on `Fin K × (Fin m → Bool)` with `J(t, y) = P_t(y) / K`.
  let J : ProbDist (Fin K × (Fin m → Bool)) :=
    { pmf := fun ty => (P ty.1).pmf ty.2 / (K : ℝ)
      nonneg := fun ty => div_nonneg ((P ty.1).nonneg ty.2) (le_of_lt hK_pos)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.sum_div, (P _).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact div_self (ne_of_gt hK_pos) }
  -- Apply `H(Y_1^m | T, Y_1^{m-1}) ≤ H(Y_1^m | Y_1^{m-1})`, i.e.,
  -- `H(T, Y_1^m) - H(T, Y_1^{m-1}) ≤ H(Y_1^m) - H(Y_1^{m-1})`!
  -- This is `condMutualInfo ≥ 0` = `I(T; Y_m | Y_1^{m-1}) ≥ 0`, proved via `klDivergence_nonneg` or
  -- equivalently `shannonEntropy (J.map (fun (t, y) => ((t, vecInit y), y))) - shannonEntropy (J.map (fun (t, y) => (t, vecInit y))) ≤ ...`!
  -- Actually, `H(T, Y_1^m) = log2 K + (1/K) ∑_t H(P_t)` and `H(T, Y_1^{m-1}) = log2 K + (1/K) ∑_t H(P_t.map vecInit)`!
  -- And `H(T, Y_1^m) - H(T, Y_1^{m-1}) ≤ H(Y_1^m) - H(Y_1^{m-1})` is literally `I(T; Y_1^m) ≥ I(T; Y_1^{m-1})`
  -- which is data processing for `mutualInfo` (`mutualInfo_map_snd_le` in `Bridge`)!!
  have hdpi : mutualInfo (J.map (Prod.map id vecInit)) ≤ mutualInfo J := by
    exact mutualInfo_map_right_le J vecInit
  -- Compute `mutualInfo J` and `mutualInfo (J.map (Prod.map id vecInit))`!
  have hJ_fst : J.fst = (J.map (Prod.map id vecInit)).fst := by
    apply probDist_ext; intro t
    unfold ProbDist.fst ProbDist.map; dsimp only [J]
    trans ((∑ y : Fin m → Bool, (P t).pmf y) / (K : ℝ))
    · rw [Finset.sum_div]
    · rw [Finset.sum_comm]
      trans (∑ ty : Fin K × (Fin m → Bool), if ty.1 = t then (P ty.1).pmf ty.2 / (K : ℝ) else 0)
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
        · simp [Finset.sum_div]
        · intro t' _ hne; apply Finset.sum_eq_zero; intro y _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun ty _ => ?_
        rw [Finset.sum_eq_single (vecInit ty.2)]
        · simp [Prod.map]
        · intro y' _ hne; simp [Prod.map, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hJ_snd : J.snd = P_avg := by
    apply probDist_ext; intro y
    unfold ProbDist.snd; dsimp only [J, P_avg]; rw [Finset.sum_div]
  have hJinit_snd : (J.map (Prod.map id vecInit)).snd = P_avg.map vecInit := by
    apply probDist_ext; intro y'
    unfold ProbDist.snd ProbDist.map; dsimp only [J, P_avg]
    rw [Finset.sum_comm]
    trans (∑ ty : Fin K × (Fin m → Bool), if vecInit ty.2 = y' then (P ty.1).pmf ty.2 / (K : ℝ) else 0)
    · refine Finset.sum_congr rfl fun ty _ => ?_
      rw [Finset.sum_eq_single ty.1]
      · by_cases hy : vecInit ty.2 = y' <;> simp [Prod.map, hy]
      · intro t' _ hne; simp [Prod.map, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : vecInit y = y'
      · simp [hy, Finset.sum_div]
      · simp [hy]
  -- Compute `shannonEntropy J - shannonEntropy (J.map (Prod.map id vecInit))`!
  have hH_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (Q : Fin K → ProbDist α),
      shannonEntropy ({ pmf := fun ta : Fin K × α => (Q ta.1).pmf ta.2 / (K : ℝ)
                        nonneg := fun ta => div_nonneg ((Q ta.1).nonneg ta.2) (le_of_lt hK_pos)
                        sum_one := by
                          rw [Fintype.sum_prod_type]
                          simp_rw [← Finset.sum_div, (Q _).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                          exact div_self (ne_of_gt hK_pos) } : ProbDist (Fin K × α)) =
        log2 (K : ℝ) + (∑ t : Fin K, shannonEntropy (Q t)) / (K : ℝ) := by
    intro α _ _ Q
    unfold shannonEntropy; dsimp only
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (t : Fin K) (a : α),
        negPLogP ((Q t).pmf a / (K : ℝ)) =
          (Q t).pmf a * (log2 (K : ℝ) / (K : ℝ)) + negPLogP ((Q t).pmf a) / (K : ℝ) := by
      intro t a
      by_cases hp : (Q t).pmf a ≤ 0
      · have hp0 : (Q t).pmf a = 0 := le_antisymm hp ((Q t).nonneg a)
        simp [hp0, negPLogP]
      · have hpos : 0 < (Q t).pmf a := lt_of_not_ge hp
        have hdiv_pos : 0 < (Q t).pmf a / (K : ℝ) := div_pos hpos hK_pos
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hdiv_pos), if_neg (not_le.mpr hpos), Real.log_div (ne_of_gt hpos) (ne_of_gt hK_pos)]
        ring
    trans (∑ t : Fin K, (log2 (K : ℝ) / (K : ℝ) + shannonEntropy (Q t) / (K : ℝ)))
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, (Q t).sum_one, one_mul, ← Finset.sum_div]
      rfl
    · rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      have hconst : (∑ _t : Fin K, log2 (K : ℝ)) / (K : ℝ) = log2 (K : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
        field_simp [hK_ne]
      rw [hconst]
      rfl
  have hHJ : shannonEntropy J = log2 (K : ℝ) + (∑ t : Fin K, shannonEntropy (P t)) / (K : ℝ) :=
    hH_split P
  have hHJinit_eq : J.map (Prod.map id vecInit) =
      { pmf := fun ty : Fin K × (Fin (m - 1) → Bool) => ((P ty.1).map vecInit).pmf ty.2 / (K : ℝ)
        nonneg := fun ty => div_nonneg (((P ty.1).map vecInit).nonneg ty.2) (le_of_lt hK_pos)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.sum_div, ((P _).map vecInit).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact div_self (ne_of_gt hK_pos) } := by
    apply probDist_ext; intro ⟨t, y'⟩
    unfold ProbDist.map; dsimp only [J]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by by_cases hy : vecInit y = y' <;> simp [hy]
    · intro t' _ hne; apply Finset.sum_eq_zero; intro y _; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHJinit : shannonEntropy (J.map (Prod.map id vecInit)) =
      log2 (K : ℝ) + (∑ t : Fin K, shannonEntropy ((P t).map vecInit)) / (K : ℝ) := by
    rw [hHJinit_eq]; exact hH_split (fun t => (P t).map vecInit)
  unfold mutualInfo at hdpi
  rw [← hJ_fst, hJ_snd, hJinit_snd, hHJ, hHJinit] at hdpi
  rw [Finset.sum_sub_distrib, sub_div]
  linarith

/-- **Theorem 2(c) (`thm:nonmarkov`)**:
For every time-homogeneous order-`r` Markov kernel `κ`, arbitrary initial context
distribution `π₀`, and initial ball `s₀`, there exists `B < C_TD` and `N : ℕ` such that
`(1 / n) I(X^n; Ỹ^n) ≤ B` for all `n ≥ N`. -/
theorem thm_nonmarkov_c (cert : WitnessFiniteSquareCert) {r : ℕ}
    (κ : MarkovKernel r) (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) :
    ∃ B : ℝ, B < C_TD ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 / (n : ℝ)) * mutualInfo (channelJointDist s₀ (markovInitInputDist κ π₀ n)) ≤ B := by
  by_contra hno
  push_neg at hno
  -- Build a strictly increasing sequence `n_k ≥ 1` with `(1/n_k) I(X^{n_k}; Y^{n_k}) > C_TD - 1/(k+1)`.
  have hex_step : ∀ k : ℕ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧
      C_TD - 1 / ((k + 1 : ℕ) : ℝ) <
        (1 / (n : ℝ)) * mutualInfo (channelJointDist s₀ (markovInitInputDist κ π₀ n)) := by
    intro k N₀
    have hlt : C_TD - 1 / ((k + 1 : ℕ) : ℝ) < C_TD := by
      have : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨n, hn, hgt⟩ := hno (C_TD - 1 / ((k + 1 : ℕ) : ℝ)) hlt (max N₀ 1)
    exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, hgt⟩
  -- Recursively define `nseq k` with `nseq k ≥ k + 1`!
  let nseq : ℕ → ℕ := fun k => Classical.choose (hex_step k (k + 1))
  have hnseq_ge : ∀ k, k + 1 ≤ nseq k := fun k => (Classical.choose_spec (hex_step k (k + 1))).1
  have hnseq_pos : ∀ k, 1 ≤ nseq k := fun k => (Classical.choose_spec (hex_step k (k + 1))).2.1
  have hnseq_gt : ∀ k, C_TD - 1 / ((k + 1 : ℕ) : ℝ) <
      (1 / ((nseq k : ℕ) : ℝ)) * mutualInfo (channelJointDist s₀ (markovInitInputDist κ π₀ (nseq k))) :=
    fun k => (Classical.choose_spec (hex_step k (k + 1))).2.2
  -- Extract a convergent subsequence of `empJointDist κ π₀ s₀ (nseq k)` in the compact simplex `Δ(JointState r)`.
  let simplex : Set (JointState r → ℝ) :=
    { q | (∀ z, 0 ≤ q z) ∧ ∑ z : JointState r, q z = 1 }
  have hsimplex_compact : IsCompact simplex := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : JointState r => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : simplex ⊆ Set.pi Set.univ fun _ : JointState r => Set.Icc (0 : ℝ) 1 := by
      rintro q ⟨hq_nn, hq_sum⟩ z _
      refine ⟨hq_nn z, ?_⟩
      calc q z ≤ ∑ w : JointState r, q w := Finset.single_le_sum (fun w _ => hq_nn w) (Finset.mem_univ z)
        _ = 1 := hq_sum
    have hclosed : IsClosed simplex := by
      have h1 : IsClosed { q : JointState r → ℝ | ∀ z, 0 ≤ q z } := by
        have : { q : JointState r → ℝ | ∀ z, 0 ≤ q z } = ⋂ z : JointState r, { q | 0 ≤ q z } := by ext; simp
        rw [this]; exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
      have h2 : IsClosed { q : JointState r → ℝ | ∑ z : JointState r, q z = 1 } :=
        isClosed_eq (continuous_finset_sum_nm _ fun z _ => continuous_apply z) continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed hsub
  have hmem : ∀ k, (empJointDist κ π₀ s₀ (nseq k) (hnseq_pos k)).pmf ∈ simplex :=
    fun k => ⟨(empJointDist κ π₀ s₀ (nseq k) (hnseq_pos k)).nonneg,
              (empJointDist κ π₀ s₀ (nseq k) (hnseq_pos k)).sum_one⟩
  obtain ⟨q_inf, hq_mem, φ, hφ_mono, hφ_tendsto⟩ := hsimplex_compact.tendsto_subseq hmem
  let π_inf : ProbDist (JointState r) := ⟨q_inf, hq_mem.1, hq_mem.2⟩
  have hnφ_tendsto : Tendsto (fun k : ℕ => ((nseq (φ k) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k => hnseq_ge (φ k)) ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
  -- Step 1: `π_inf` is joint-stationary (`IsJointStationary κ π_inf`) by telescoping!
  have hπ_inf : IsJointStationary κ π_inf := by
    intro z'
    have hcont : Continuous (fun q : JointState r → ℝ =>
        |(∑ z : JointState r, q z * jointStepProb κ z z') - q z'|) :=
      ((continuous_finset_sum_nm _ fun z _ => (continuous_apply z).mul continuous_const).sub
        (continuous_apply z')).abs
    have hlim_lhs : Tendsto (fun k : ℕ =>
        |(∑ z : JointState r, (empJointDist κ π₀ s₀ (nseq (φ k)) (hnseq_pos (φ k))).pmf z * jointStepProb κ z z') -
          (empJointDist κ π₀ s₀ (nseq (φ k)) (hnseq_pos (φ k))).pmf z'|) atTop
        (nhds |(∑ z : JointState r, π_inf.pmf z * jointStepProb κ z z') - π_inf.pmf z'|) :=
      (hcont.tendsto q_inf).comp hφ_tendsto
    have hlim_rhs : Tendsto (fun k : ℕ => (1 : ℝ) / ((nseq (φ k) : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnφ_tendsto
    have hle0 : |(∑ z : JointState r, π_inf.pmf z * jointStepProb κ z z') - π_inf.pmf z'| ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (Eventually.of_forall fun k => empJointDist_step_sub κ π₀ s₀ (nseq (φ k)) (hnseq_pos (φ k)) z')
    linarith [abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))]
  -- Step 2: For every `m ≥ 2`, `C_TD ≤ outCondEntropy m - jointMismatchRate κ π_inf`!
  have hcond_ge : ∀ (m : ℕ) (hm : 2 ≤ m),
      C_TD + jointMismatchRate κ π_inf ≤
        (markovStationaryProcess κ π_inf hπ_inf).outCondEntropy m (by omega) := by
    intro m hm
    -- For `k` large enough that `m ≤ nseq (φ k)`, define the truncated empirical average
    -- `q_trunc k := (empJointDist κ π₀ s₀ (nseq (φ k) - m + 1) _).pmf`, and show `q_trunc k → q_inf`!
    let q_trunc : ℕ → JointState r → ℝ := fun k =>
      if h : m ≤ nseq (φ k) then
        (empJointDist κ π₀ s₀ (nseq (φ k) - m + 1) (by omega)).pmf
      else q_inf
    have hq_trunc_tendsto : Tendsto q_trunc atTop (nhds q_inf) := by
      rw [tendsto_pi_nhds]; intro z
      have hq_z : Tendsto (fun k => (empJointDist κ π₀ s₀ (nseq (φ k)) (hnseq_pos (φ k))).pmf z)
          atTop (nhds (q_inf z)) :=
        (tendsto_pi_nhds.mp hφ_tendsto) z
      have hdiff : Tendsto (fun k => q_trunc k z - (empJointDist κ π₀ s₀ (nseq (φ k)) (hnseq_pos (φ k))).pmf z)
          atTop (nhds 0) := by
        apply squeeze_zero_norm' (a := fun k => (2 * (m : ℝ)) / ((nseq (φ k) : ℕ) : ℝ))
        · filter_upwards [Filter.eventually_ge_atTop m] with k hk
          have hm_le : m ≤ nseq (φ k) := by
            have h1 := hnseq_ge (φ k)
            have h2 := hφ_mono.id_le k
            dsimp only [id] at h2
            omega
          simp only [q_trunc, hm_le, ↓reduceDIte, Real.norm_eq_abs]
          unfold empJointDist; dsimp only
          set N := nseq (φ k)
          set K := N - m + 1
          have hKN : K ≤ N := by omega
          have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
          set S_K := ∑ t ∈ Finset.range K, (jointStateDist κ π₀ s₀ t).pmf z
          set S_N := ∑ t ∈ Finset.range N, (jointStateDist κ π₀ s₀ t).pmf z
          have hSK_nn : 0 ≤ S_K := Finset.sum_nonneg fun t _ => (jointStateDist κ π₀ s₀ t).nonneg z
          have hSK_le : S_K ≤ (K : ℝ) := by
            calc S_K ≤ ∑ t ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
                  calc (jointStateDist κ π₀ s₀ t).pmf z ≤ ∑ w, (jointStateDist κ π₀ s₀ t).pmf w :=
                        Finset.single_le_sum (fun w _ => (jointStateDist κ π₀ s₀ t).nonneg w) (Finset.mem_univ z)
                    _ = 1 := (jointStateDist κ π₀ s₀ t).sum_one
              _ = (K : ℝ) := by simp
          have hSN_sub : S_N - S_K = ∑ t ∈ Finset.Ico K N, (jointStateDist κ π₀ s₀ t).pmf z := by
            have := Finset.sum_range_add_sum_Ico (fun t => (jointStateDist κ π₀ s₀ t).pmf z) hKN
            linarith
          have hSN_sub_nn : 0 ≤ S_N - S_K := by
            rw [hSN_sub]; exact Finset.sum_nonneg fun t _ => (jointStateDist κ π₀ s₀ t).nonneg z
          have hSN_sub_le : S_N - S_K ≤ (m : ℝ) := by
            rw [hSN_sub]
            calc ∑ t ∈ Finset.Ico K N, (jointStateDist κ π₀ s₀ t).pmf z
                ≤ ∑ _t ∈ Finset.Ico K N, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
                  calc (jointStateDist κ π₀ s₀ t).pmf z ≤ ∑ w, (jointStateDist κ π₀ s₀ t).pmf w :=
                        Finset.single_le_sum (fun w _ => (jointStateDist κ π₀ s₀ t).nonneg w) (Finset.mem_univ z)
                    _ = 1 := (jointStateDist κ π₀ s₀ t).sum_one
              _ = ((N - K : ℕ) : ℝ) := by simp
              _ ≤ (m : ℝ) := by exact_mod_cast (show N - K ≤ m by omega)
          have hNK_le : (N : ℝ) - (K : ℝ) ≤ (m : ℝ) := by
            have : (N : ℝ) - (K : ℝ) = ((N - K : ℕ) : ℝ) := (Nat.cast_sub hKN).symm
            rw [this]; exact_mod_cast (show N - K ≤ m by omega)
          have hNK_nn : 0 ≤ (N : ℝ) - (K : ℝ) := by
            have : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
            linarith
          -- `S_K / K - S_N / N = (S_K * (N - K) - K * (S_N - S_K)) / (K * N)`
          have hident : S_K / (K : ℝ) - S_N / (N : ℝ) =
              (S_K / (K : ℝ) * ((N : ℝ) - (K : ℝ)) - (S_N - S_K)) / (N : ℝ) := by
            field_simp [ne_of_gt hK_pos, ne_of_gt hN_pos]; ring
          rw [hident, abs_div, abs_of_pos hN_pos]
          apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
          have hSK_div_le : S_K / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hSK_le
          have hSK_div_nn : 0 ≤ S_K / (K : ℝ) := div_nonneg hSK_nn (le_of_lt hK_pos)
          have h1 : S_K / (K : ℝ) * ((N : ℝ) - (K : ℝ)) ≤ (m : ℝ) := by nlinarith
          have h2 : 0 ≤ S_K / (K : ℝ) * ((N : ℝ) - (K : ℝ)) := mul_nonneg hSK_div_nn hNK_nn
          rw [abs_le]; constructor <;> linarith
        · have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((nseq (φ k) : ℕ) : ℝ)) atTop (nhds 0) := by
            simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnφ_tendsto
          simpa [div_eq_mul_inv] using hinv.const_mul (2 * (m : ℝ))
      simpa using hdiff.add hq_z
    -- For `k ≥ m`, bound `(1 / N) * I(X^N; Y^N)` by `(m - 1) / N + condEnt_m(q_trunc k) - mismatch(emp_N)`!
    have hupper_ev : ∀ᶠ k in atTop,
        C_TD - 1 / ((φ k + 1 : ℕ) : ℝ) ≤
          ((m - 1 : ℕ) : ℝ) / ((nseq (φ k) : ℕ) : ℝ) +
          (rawOutEntropy m κ.probOne (q_trunc k) - rawOutEntropy (m - 1) κ.probOne (q_trunc k)) -
          rawMismatchRate κ.probOne (empJointDist κ π₀ s₀ (nseq (φ k)) (hnseq_pos (φ k))).pmf := by
      filter_upwards [Filter.eventually_ge_atTop m] with k hk
      set N := nseq (φ k)
      have hm_le : m ≤ N := by
        have h1 := hnseq_ge (φ k); have h2 := hφ_mono.id_le k; dsimp only [id] at h2; omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK_pos : (0 : ℝ) < ((N - m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgt := hnseq_gt (φ k)
      -- Split `mutualInfo = shannonEntropy Y - condEntropy (Y | X)`
      have hMI_split : mutualInfo (channelJointDist s₀ (markovInitInputDist κ π₀ N)) =
          shannonEntropy (channelJointDist s₀ (markovInitInputDist κ π₀ N)).snd -
          condEntropy ((channelJointDist s₀ (markovInitInputDist κ π₀ N)).map Prod.swap) := by
        unfold mutualInfo condEntropy
        rw [shannonEntropy_swap, snd_map_swap]; ring
      rw [hMI_split, markov_condEntropy_eq_emp_mismatch (hnseq_pos (φ k)) κ π₀ s₀] at hgt
      -- Bound `shannonEntropy Y` using `shannonEntropy_vec_le_window_sum` + `markov_out_window_marginal` + `condEntropy_concave_avg`!
      have hY_ub := shannonEntropy_vec_le_window_sum hm hm_le
        (channelJointDist s₀ (markovInitInputDist κ π₀ N)).snd
      have hslice_eq : ∀ t : Fin (N - m + 1),
          ((channelJointDist s₀ (markovInitInputDist κ π₀ N)).snd).map (fun y => vecSlice y t.1 (by omega : t.1 + m ≤ N)) =
          Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t.1) m) :=
        fun t => markov_out_window_marginal (by omega) κ π₀ s₀
      simp_rw [hslice_eq] at hY_ub
      have hconc := condEntropy_concave_avg (by omega : 1 ≤ N - m + 1)
        (fun t : Fin (N - m + 1) => Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t.1) m))
      -- Identify `P_avg` with `Q_nu (markovNu κ (empJointDist κ π₀ s₀ (N - m + 1) _) m)`!
      let empK := empJointDist κ π₀ s₀ (N - m + 1) (by omega)
      have hPavg : ({ pmf := fun y => (∑ t : Fin (N - m + 1), (Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t.1) m)).pmf y) / ((N - m + 1 : ℕ) : ℝ)
                      nonneg := fun y => div_nonneg (Finset.sum_nonneg fun t _ => (Q_nu _).nonneg y) (Nat.cast_nonneg _)
                      sum_one := by
                        rw [← Finset.sum_div, Finset.sum_comm]
                        simp_rw [(Q_nu _).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                        exact div_self (ne_of_gt hK_pos) } : ProbDist (Fin m → Bool)) =
          Q_nu (markovNu κ empK m) := by
        apply probDist_ext; intro y
        change (∑ t : Fin (N - m + 1), (Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t.1) m)).pmf y) / ((N - m + 1 : ℕ) : ℝ) =
          (Q_nu (markovNu κ empK m)).pmf y
        rw [Fin.sum_univ_eq_sum_range (fun t => (Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t) m)).pmf y) (N - m + 1)]
        unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod markovNu empK empJointDist
        dsimp only
        rw [Finset.sum_comm]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun bxc _ => ?_
        by_cases h : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y)
        · simp only [h, ↓reduceIte]
          rw [← Finset.sum_mul, Finset.sum_comm, ← div_mul_eq_mul_div]
          congr 1
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_mul, div_mul_eq_mul_div]
        · simp [h]
      rw [hPavg] at hconc
      -- Also identify `(Q_nu (markovNu κ empK m)).map vecInit = Q_nu (markovNu κ empK (m - 1))`!
      have hinit_eq : (Q_nu (markovNu κ empK m)).map vecInit = Q_nu (markovNu κ empK (m - 1)) := by
        apply probDist_ext; intro y'
        have hcons := markovNu_consistent κ empK (m - 1)
        have hm1 : (m - 1) + 1 = m := by omega
        -- Direct channel prefix marginal: `vecInit (trapdoorOut b x c) = trapdoorOut b (vecInit x) (vecInit c)`.
        have hL : (∑ y : Fin m → Bool, if vecInit y = y' then
            ∑ bx : Bool × (Fin m → Bool), ∑ bxc : (Bool × (Fin m → Bool)) × (Fin m → Bool),
              if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
                (markovNu κ empK m).pmf bxc.1 * (coinDist m).pmf bxc.2
              else 0
          else 0) =
            ∑ bx : Bool × (Fin m → Bool), (markovNu κ empK m).pmf bx *
              ∑ c : Fin m → Bool, if vecInit (trapdoorOut bx.1 bx.2 c) = y' then (coinDist m).pmf c else 0 := by
          trans (∑ bxc : (Bool × (Fin m → Bool)) × (Fin m → Bool),
              if vecInit (trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = y' then
                (markovNu κ empK m).pmf bxc.1 * (coinDist m).pmf bxc.2
              else 0)
          · trans (∑ bxc : (Bool × (Fin m → Bool)) × (Fin m → Bool),
                ∑ y : Fin m → Bool, if vecInit y = y' then
                  ∑ bx : Bool × (Fin m → Bool),
                    if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
                      (markovNu κ empK m).pmf bxc.1 * (coinDist m).pmf bxc.2
                    else 0
                else 0)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hy : vecInit y = y'
              · simp only [hy, ↓reduceIte]; rw [Finset.sum_comm]
              · simp [hy]
            · refine Finset.sum_congr rfl fun bxc _ => ?_
              rw [Finset.sum_eq_single (trapdoorOut bxc.1.1 bxc.1.2 bxc.2)]
              · by_cases hy : vecInit (trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = y'
                · simp only [hy, ↓reduceIte]
                  rw [Finset.sum_eq_single bxc.1]
                  · simp
                  · intro bx _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · simp [hy]
              · intro y _ hne
                by_cases hy : vecInit y = y'
                · simp only [hy, ↓reduceIte]; apply Finset.sum_eq_zero; intro bx _; simp [Ne.symm hne]
                · simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun bx _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        have hR : (∑ bx : Bool × (Fin (m - 1) → Bool), ∑ bxc : (Bool × (Fin (m - 1) → Bool)) × (Fin (m - 1) → Bool),
            if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y') then
              (markovNu κ empK (m - 1)).pmf bxc.1 * (coinDist (m - 1)).pmf bxc.2
            else 0) =
            ∑ bx : Bool × (Fin (m - 1) → Bool), (markovNu κ empK (m - 1)).pmf bx *
              ∑ c : Fin (m - 1) → Bool, if trapdoorOut bx.1 bx.2 c = y' then (coinDist (m - 1)).pmf c else 0 := by
          rw [Finset.sum_comm]
          trans (∑ bxc : (Bool × (Fin (m - 1) → Bool)) × (Fin (m - 1) → Bool),
              if trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y' then
                (markovNu κ empK (m - 1)).pmf bxc.1 * (coinDist (m - 1)).pmf bxc.2
              else 0)
          · refine Finset.sum_congr rfl fun bxc _ => ?_
            rw [Finset.sum_eq_single bxc.1]
            · by_cases hy : trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y' <;> simp [hy]
            · intro bx _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun bx _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        have hL_eq : ((Q_nu (markovNu κ empK m)).map vecInit).pmf y' =
            ∑ y : Fin m → Bool, if vecInit y = y' then
              ∑ bx : Bool × (Fin m → Bool), ∑ bxc : (Bool × (Fin m → Bool)) × (Fin m → Bool),
                if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
                  (markovNu κ empK m).pmf bxc.1 * (coinDist m).pmf bxc.2
                else 0
            else 0 := by
          unfold ProbDist.map; dsimp only
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : vecInit y = y'
          · simp only [hy, ↓reduceIte, Q_nu, channelJointDistB, ProbDist.snd, ProbDist.map, ProbDist.prod]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
          · simp [hy]
        have hR_eq : (Q_nu (markovNu κ empK (m - 1))).pmf y' =
            ∑ bx : Bool × (Fin (m - 1) → Bool), ∑ bxc : (Bool × (Fin (m - 1) → Bool)) × (Fin (m - 1) → Bool),
              if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y') then
                (markovNu κ empK (m - 1)).pmf bxc.1 * (coinDist (m - 1)).pmf bxc.2
              else 0 := by
          simp only [Q_nu, channelJointDistB, ProbDist.snd, ProbDist.map, ProbDist.prod]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        rw [hL_eq, hR_eq, hL, hR]
        -- Factor `Fin m → Bool` via `Fin ((m - 1) + 1) → Bool ≃ (Fin (m - 1) → Bool) × Bool`!
        let eM : (Fin (m - 1) → Bool) × Bool ≃ (Fin m → Bool) :=
          { toFun := fun ⟨v, b⟩ i => if h : i.1 < m - 1 then v ⟨i.1, h⟩ else b
            invFun := fun x => (vecInit x, x ⟨m - 1, by omega⟩)
            left_inv := fun ⟨v, b⟩ => Prod.ext (by funext i; simp [vecInit, i.2]) (by simp)
            right_inv := fun x => by
              funext i; by_cases h : i.1 < m - 1
              · simp [h, vecInit]
              · have hi : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega); simp [h, hi] }
        have hinit_out : ∀ (b : Bool) (x c : Fin m → Bool),
            vecInit (trapdoorOut b x c) = trapdoorOut b (vecInit x) (vecInit c) := by
          intro b x c; funext i
          have hst : ∀ (k : ℕ) (hk : k ≤ m - 1),
              stateAt b x c ⟨k, by omega⟩ = stateAt b (vecInit x) (vecInit c) ⟨k, by omega⟩ := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ihk =>
              intro hk
              have h1 := stateAt_succ b x c ⟨k, by omega⟩
              have h2 := stateAt_succ b (vecInit x) (vecInit c) ⟨k, by omega⟩
              change stateAt b x c (Fin.succ ⟨k, by omega⟩) =
                stateAt b (vecInit x) (vecInit c) (Fin.succ ⟨k, by omega⟩)
              rw [h1, h2]
              change (trapdoorStep (stateAt b x c ⟨k, by omega⟩) (x ⟨k, by omega⟩) (c ⟨k, by omega⟩)).2 =
                (trapdoorStep (stateAt b (vecInit x) (vecInit c) ⟨k, by omega⟩) (vecInit x ⟨k, by omega⟩) (vecInit c ⟨k, by omega⟩)).2
              rw [ihk (by omega)]; rfl
          unfold vecInit trapdoorOut
          change (trapdoorStep (stateAt b x c ⟨i.1, by omega⟩) (x ⟨i.1, by omega⟩) (c ⟨i.1, by omega⟩)).1 = _
          rw [hst i.1 (Nat.le_of_lt i.2)]; rfl
        have hcoin_sum : ∀ (b : Bool) (x : Fin m → Bool),
            (∑ c : Fin m → Bool, if vecInit (trapdoorOut b x c) = y' then (coinDist m).pmf c else 0) =
            ∑ c' : Fin (m - 1) → Bool, if trapdoorOut b (vecInit x) c' = y' then (coinDist (m - 1)).pmf c' else 0 := by
          intro b x
          simp_rw [hinit_out]
          rw [← Fintype.sum_equiv eM _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c' _ => ?_
          have hvi : ∀ bc : Bool, vecInit (eM (c', bc)) = c' := fun bc => by
            funext i; simp [vecInit, eM, i.2]
          simp_rw [hvi]
          by_cases hy : trapdoorOut b (vecInit x) c' = y'
          · simp only [hy, ↓reduceIte, Fintype.sum_bool]
            rw [coinDist_pmf, coinDist_pmf, coinDist_pmf]
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring
          · simp [hy]
        simp_rw [hcoin_sum]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Fintype.sum_equiv eM _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => ?_
        have hvi : ∀ bx : Bool, vecInit (eM (x', bx)) = x' := fun bx => by
          funext i; simp [vecInit, eM, i.2]
        simp_rw [hvi, ← Finset.sum_mul]
        congr 1
        -- `∑ bx, (markovNu κ empK m).pmf (b, eM (x', bx)) = (markovNu κ empK (m - 1)).pmf (b, x')`
        have hcons_pt := congrArg (fun Q => Q.pmf (b, x')) hcons
        unfold ProbDist.map at hcons_pt; dsimp only at hcons_pt
        symm
        rw [← hcons_pt, Fintype.sum_prod_type, Finset.sum_eq_single b]
        · let eM' : (Fin (m - 1) → Bool) × Bool ≃ (Fin ((m - 1) + 1) → Bool) :=
            eM.trans (Equiv.arrowCongr (finCongr hm1.symm) (Equiv.refl Bool))
          rw [← Fintype.sum_equiv eM' _ _ (fun _ => rfl), Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x']
          · refine Finset.sum_congr rfl fun bx _ => ?_
            have hpre : vecPrefix (eM' (x', bx)) (Nat.le_succ (m - 1)) = x' := by
              funext i; simp [vecPrefix, eM', eM, i.2]
            simp only [hpre, ↓reduceIte]
            have heq_m : ∀ (k : ℕ) (hk : k = m - 1 + 1) (v : Fin k → Bool),
                (markovNu κ empK k).pmf (b, v) =
                (markovNu κ empK (m - 1 + 1)).pmf (b, Equiv.arrowCongr (finCongr hk) (Equiv.refl Bool) v) := by
              intro k hk v; subst hk; rfl
            exact (heq_m m hm1.symm (eM (x', bx))).symm
          · intro v _ hne
            apply Finset.sum_eq_zero; intro bx _
            have hpre : vecPrefix (eM' (v, bx)) (Nat.le_succ (m - 1)) = v := by
              funext i; simp [vecPrefix, eM', eM, i.2]
            simp [hpre, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hne; apply Finset.sum_eq_zero; intro x _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Now combine `hY_ub`, `hconc`, and `hgt`!
      have hcond_nn : 0 ≤ shannonEntropy (Q_nu (markovNu κ empK m)) -
          shannonEntropy ((Q_nu (markovNu κ empK m)).map vecInit) := by
        have := shannonEntropy_map_le vecInit (Q_nu (markovNu κ empK m)); linarith
      have hsum_le : (∑ t : Fin (N - m + 1),
          (shannonEntropy (Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t.1) m)) -
           shannonEntropy ((Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t.1) m)).map vecInit))) ≤
          (N : ℝ) * (shannonEntropy (Q_nu (markovNu κ empK m)) -
            shannonEntropy ((Q_nu (markovNu κ empK m)).map vecInit)) := by
        have h1 : (∑ t : Fin (N - m + 1),
            (shannonEntropy (Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t.1) m)) -
             shannonEntropy ((Q_nu (markovNu κ (jointStateDist κ π₀ s₀ t.1) m)).map vecInit))) ≤
            ((N - m + 1 : ℕ) : ℝ) * (shannonEntropy (Q_nu (markovNu κ empK m)) -
              shannonEntropy ((Q_nu (markovNu κ empK m)).map vecInit)) := by
          have := (div_le_iff₀ hK_pos).mp hconc
          linarith
        have hKN : ((N - m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - m + 1 ≤ N by omega)
        nlinarith
      have hY_le : shannonEntropy (channelJointDist s₀ (markovInitInputDist κ π₀ N)).snd ≤
          ((m - 1 : ℕ) : ℝ) + (N : ℝ) * (rawOutEntropy m κ.probOne (q_trunc k) - rawOutEntropy (m - 1) κ.probOne (q_trunc k)) := by
        have hq_eq : q_trunc k = empK.pmf := by dsimp only [q_trunc]; exact dif_pos hm_le
        rw [hq_eq, rawOutEntropy_eq, rawOutEntropy_eq, ← hinit_eq]
        linarith
      have hdiv_le : (1 / (N : ℝ)) * (shannonEntropy (channelJointDist s₀ (markovInitInputDist κ π₀ N)).snd -
          (N : ℝ) * jointMismatchRate κ (empJointDist κ π₀ s₀ N (hnseq_pos (φ k)))) ≤
          ((m - 1 : ℕ) : ℝ) / (N : ℝ) +
          (rawOutEntropy m κ.probOne (q_trunc k) - rawOutEntropy (m - 1) κ.probOne (q_trunc k)) -
          rawMismatchRate κ.probOne (empJointDist κ π₀ s₀ N (hnseq_pos (φ k))).pmf := by
        rw [rawMismatchRate_eq]
        have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
        have h1 := mul_le_mul_of_nonneg_left (show shannonEntropy (channelJointDist s₀ (markovInitInputDist κ π₀ N)).snd -
            (N : ℝ) * jointMismatchRate κ (empJointDist κ π₀ s₀ N (hnseq_pos (φ k))) ≤
            ((m - 1 : ℕ) : ℝ) + (N : ℝ) * (rawOutEntropy m κ.probOne (q_trunc k) - rawOutEntropy (m - 1) κ.probOne (q_trunc k)) -
            (N : ℝ) * jointMismatchRate κ (empJointDist κ π₀ s₀ N (hnseq_pos (φ k))) by linarith)
            (show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity)
        have hR : (1 / (N : ℝ)) * (((m - 1 : ℕ) : ℝ) + (N : ℝ) * (rawOutEntropy m κ.probOne (q_trunc k) -
            rawOutEntropy (m - 1) κ.probOne (q_trunc k)) - (N : ℝ) * jointMismatchRate κ (empJointDist κ π₀ s₀ N (hnseq_pos (φ k)))) =
            ((m - 1 : ℕ) : ℝ) / (N : ℝ) + (rawOutEntropy m κ.probOne (q_trunc k) - rawOutEntropy (m - 1) κ.probOne (q_trunc k)) -
            jointMismatchRate κ (empJointDist κ π₀ s₀ N (hnseq_pos (φ k))) := by
          field_simp [hN_ne]
        linarith
      linarith
    -- Pass to the limit `k → ∞`!
    have hlim_lhs : Tendsto (fun k : ℕ => C_TD - 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds C_TD) := by
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
      simpa using tendsto_const_nhds.sub hinv
    have hlim_rhs : Tendsto (fun k : ℕ =>
        ((m - 1 : ℕ) : ℝ) / ((nseq (φ k) : ℕ) : ℝ) +
        (rawOutEntropy m κ.probOne (q_trunc k) - rawOutEntropy (m - 1) κ.probOne (q_trunc k)) -
        rawMismatchRate κ.probOne (empJointDist κ π₀ s₀ (nseq (φ k)) (hnseq_pos (φ k))).pmf) atTop
        (nhds (0 + (rawOutEntropy m κ.probOne q_inf - rawOutEntropy (m - 1) κ.probOne q_inf) -
          rawMismatchRate κ.probOne q_inf)) := by
      have h1 : Tendsto (fun k : ℕ => ((m - 1 : ℕ) : ℝ) / ((nseq (φ k) : ℕ) : ℝ)) atTop (nhds 0) := by
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((nseq (φ k) : ℕ) : ℝ)) atTop (nhds 0) := by
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnφ_tendsto
        simpa [div_eq_mul_inv] using hinv.const_mul ((m - 1 : ℕ) : ℝ)
      have h2 : Tendsto (fun k => rawOutEntropy m κ.probOne (q_trunc k)) atTop
          (nhds (rawOutEntropy m κ.probOne q_inf)) :=
        (((continuous_rawOutEntropy m).comp (continuous_const.prodMk continuous_id)).tendsto q_inf).comp hq_trunc_tendsto
      have h3 : Tendsto (fun k => rawOutEntropy (m - 1) κ.probOne (q_trunc k)) atTop
          (nhds (rawOutEntropy (m - 1) κ.probOne q_inf)) :=
        (((continuous_rawOutEntropy (m - 1)).comp (continuous_const.prodMk continuous_id)).tendsto q_inf).comp hq_trunc_tendsto
      have h4 : Tendsto (fun k => rawMismatchRate κ.probOne (empJointDist κ π₀ s₀ (nseq (φ k)) (hnseq_pos (φ k))).pmf)
          atTop (nhds (rawMismatchRate κ.probOne q_inf)) :=
        ((continuous_rawMismatchRate.comp (continuous_const.prodMk continuous_id)).tendsto q_inf).comp hφ_tendsto
      exact (h1.add (h2.sub h3)).sub h4
    have hlim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hupper_ev
    have hout_m : rawOutEntropy m κ.probOne q_inf =
        shannonEntropy ((markovStationaryProcess κ π_inf hπ_inf).outDist m) :=
      rawOutEntropy_eq κ π_inf m
    have hout_m1 : rawOutEntropy (m - 1) κ.probOne q_inf =
        shannonEntropy (((markovStationaryProcess κ π_inf hπ_inf).outDist m).map vecInit) := by
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      subst hm'
      simp only [Nat.add_sub_cancel]
      rw [(markovStationaryProcess κ π_inf hπ_inf).outDist_init m']
      exact rawOutEntropy_eq κ π_inf m'
    have hmis_eq : rawMismatchRate κ.probOne q_inf = jointMismatchRate κ π_inf :=
      rawMismatchRate_eq κ π_inf
    unfold StationaryJointProcess.outCondEntropy
    rw [hout_m, hout_m1, hmis_eq] at hlim
    linarith
  -- Step 3: By `le_outEntropyRate_of_le_cond`, `C_TD ≤ statRate(κ, π_inf)`, contradicting Theorem 2(a)!
  have hrate_ge : C_TD ≤ (markovStationaryProcess κ π_inf hπ_inf).statRate := by
    unfold StationaryJointProcess.statRate
    rw [markovStationaryProcess_mismatchRate]
    have := (markovStationaryProcess κ π_inf hπ_inf).le_outEntropyRate_of_le_cond hcond_ge
    linarith
  exact not_lt_of_ge hrate_ge (thm_nonmarkov_a cert κ π_inf hπ_inf)

/-- **Theorem 2(c) (`Filter.limsup` form)**:
`limsup_{n → ∞} (1 / n) I(X^n; Ỹ^n) < C_TD` for every time-homogeneous order-`r`
Markov kernel `κ`, arbitrary initial context distribution `π₀`, and initial ball `s₀`. -/
theorem thm_nonmarkov_c_limsup (cert : WitnessFiniteSquareCert) {r : ℕ}
    (κ : MarkovKernel r) (π₀ : ProbDist (Fin r → Bool)) (s₀ : Bool) :
    Filter.limsup
      (fun n : ℕ => (1 / (n : ℝ)) * mutualInfo (channelJointDist s₀ (markovInitInputDist κ π₀ n)))
      Filter.atTop < C_TD := by
  obtain ⟨B, hB_lt, N, hN⟩ := thm_nonmarkov_c cert κ π₀ s₀
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => (1 / (n : ℝ)) * mutualInfo (channelJointDist s₀ (markovInitInputDist κ π₀ n))) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n =>
      mul_nonneg (by positivity) (mutualInfo_nonneg _)
  have hle : Filter.limsup
      (fun n : ℕ => (1 / (n : ℝ)) * mutualInfo (channelJointDist s₀ (markovInitInputDist κ π₀ n)))
      Filter.atTop ≤ B :=
    Filter.limsup_le_of_le hcobdd (Filter.eventually_atTop.mpr ⟨N, hN⟩)
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

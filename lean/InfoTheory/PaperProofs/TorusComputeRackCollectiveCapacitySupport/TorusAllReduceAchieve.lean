import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusAllReduceConverse

/-!
# Appendix A: Hierarchical Unidirectional-Ring All-Reduce Achievability

Formalizes Appendix A (`app:ring`) and the All-Reduce achievability component of Theorems 2 and 3:
1. `ZeroErrTorusAlgo m G Lin Lout`: deterministic zero-error interactive torus protocol
   transforming `Lin` inputs per node into `Lout` outputs per node, with sequential composition
   (`seqComp`) and parallel composition (`parComp`).
2. 1D unidirectional Reduce-Scatter (`reduceScatter1D`) and All-Gather (`allGather1D`) primitives
   along any axis `r` and direction `dir ∈ {true, false}`, each incurring exact link load
   `(m_r - 1) * ⌈c log₂ |G|⌉` bits on `L_r^{dir}` and `0` on all other links.
3. Hierarchical composition (`hierRingAlgo`) along any axis permutation `σ` and direction vector
   `dir : Fin d → Bool`, achieving exact `S`-fiber reduction with zero error and per-link loads
   matching `2 * greedyVertex (gSubtorus m S) σ r`.
4. Finite-`T` integer rounding/padding (`torus_allreduce_achievable`): any convex combination of
   greedy vertices with directional split `2 * R * u_r ≤ f_r^+ + f_r^-` is operationally feasible
   under Definition 2(iii) (`TorusAllReduceFeasible`) with zero error (`ε_n = 0`).
-/

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-! ### 1. Zero-Error Interactive Torus Algorithms and Combinators -/

/-- Exact bit count `⌈c * log₂ |G|⌉` sufficient to encode `Fin c → G` (`|G|^c ≤ 2^{bitCount}`). -/
noncomputable def groupVecBits (G : Type*) [Fintype G] (c : ℕ) : ℕ :=
  Nat.ceil ((c : ℝ) * log2 (Fintype.card G : ℝ))

lemma card_fun_le_two_pow_groupVecBits (G : Type*) [Fintype G] (hG : 2 ≤ Fintype.card G) (c : ℕ) :
    Fintype.card (Fin c → G) ≤ 2 ^ (groupVecBits G c) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card G)
  have hreal : ((Fintype.card G ^ c : ℕ) : ℝ) ≤ ((2 ^ groupVecBits G c : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hlog : Real.log ((Fintype.card G : ℝ) ^ c) ≤ Real.log ((2 : ℝ) ^ groupVecBits G c) := by
      rw [Real.log_pow, Real.log_pow]
      have hceil : (c : ℝ) * log2 (Fintype.card G : ℝ) ≤ (groupVecBits G c : ℝ) :=
        Nat.le_ceil _
      unfold log2 at hceil
      have hmul := mul_le_mul_of_nonneg_right hceil hlog2.le
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      have hsimp : (c : ℝ) * (Real.log (Fintype.card G : ℝ) / Real.log 2) * Real.log 2 =
          (c : ℝ) * Real.log (Fintype.card G : ℝ) := by field_simp
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast hreal

lemma groupVecBits_le (G : Type*) [Fintype G] (hG : 2 ≤ Fintype.card G) (c : ℕ) :
    (groupVecBits G c : ℝ) ≤ (c : ℝ) * log2 (Fintype.card G : ℝ) + 1 := by
  unfold groupVecBits
  have hnn : 0 ≤ (c : ℝ) * log2 (Fintype.card G : ℝ) := by
    unfold log2
    have h2 : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hG
    exact mul_nonneg (Nat.cast_nonneg c)
      (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos (by norm_num))))
  exact le_of_lt (Nat.ceil_lt_add_one hnn)

/-- A deterministic zero-error interactive algorithm on the `d`-dimensional torus transforming
    `Lin` group elements per node into `Lout` group elements per node. -/
structure ZeroErrTorusAlgo {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (G : Type*) [CommGroup G] [Fintype G] (Lin Lout : ℕ) where
  Tsteps : ℕ
  sched : Fin Tsteps → TorusVertex m × TorusVertex m
  sched_mem : ∀ t, sched t ∈ torusLinks m
  Msg : Fin Tsteps → Type
  [msgFintype : ∀ t, Fintype (Msg t)]
  [msgDecEq : ∀ t, DecidableEq (Msg t)]
  bitBudget : Fin Tsteps → ℕ
  card_le_pow : ∀ t, Fintype.card (Msg t) ≤ 2 ^ (bitBudget t)
  enc : (t : Fin Tsteps) → (Fin Lin → G) →
    ((s : { s : Fin Tsteps // s.val < t.val ∧ (sched s).2 = (sched t).1 }) → Msg s.1) → Msg t
  dec : (v : TorusVertex m) → (Fin Lin → G) →
    ((s : { s : Fin Tsteps // (sched s).2 = v }) → Msg s.1) → (Fin Lout → G)

attribute [instance] ZeroErrTorusAlgo.msgFintype
attribute [instance] ZeroErrTorusAlgo.msgDecEq

namespace ZeroErrTorusAlgo

variable {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)] {G : Type*} [CommGroup G] [Fintype G]

/-- Helper: `torusStep r false v ≠ torusStep r true v` when `m r ≥ 3`. -/
private lemma torusStep_ne_dir_ach {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (r : Fin d) (v : TorusVertex m) :
    torusStep r false v ≠ torusStep r true v := by
  intro h
  have hr := congrFun h r
  simp only [torusStep, Function.update_self, Bool.false_eq_true, ↓reduceIte] at hr
  have h2 : (2 : ZMod (m r)) = 0 := by
    have : (v r + 1) - (v r - 1) = 0 := by rw [hr, sub_self]
    ring_nf at this; exact this
  have hv : ((2 : ℕ) : ZMod (m r)).val = 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hm r; omega)]
  simp only [Nat.cast_ofNat] at hv
  rw [h2, ZMod.val_zero] at hv
  have := hm r; omega

private lemma torusStep_cancel_true_ach {d : ℕ} {m : Fin d → ℕ} (r : Fin d) (v : TorusVertex m) :
    torusStep r true (torusStep r false v) = v := by
  funext r'; by_cases h : r' = r
  · subst h; simp [torusStep]
  · simp [torusStep, h]

private lemma torusStep_cancel_false_ach {d : ℕ} {m : Fin d → ℕ} (r : Fin d) (v : TorusVertex m) :
    torusStep r false (torusStep r true v) = v := by
  funext r'; by_cases h : r' = r
  · subst h; simp [torusStep]
  · simp [torusStep, h]

/-- Canonical equivalence `ZMod n ≃ Fin n` for `[NeZero n]`. -/
def zmodFinEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun a := ⟨a.val, a.val_lt⟩
  invFun i := (i.val : ZMod n)
  left_inv a := ZMod.natCast_zmod_val a
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- Execute step `t` of a deterministic torus algorithm. -/
def runMsg {Lin Lout : ℕ} (A : ZeroErrTorusAlgo m G Lin Lout)
    (x : TorusVertex m → (Fin Lin → G)) (t : Fin A.Tsteps) : A.Msg t :=
  A.enc t (x (A.sched t).1) (fun s => A.runMsg x s.1)
termination_by t.val
decreasing_by exact s.2.1

lemma runMsg_eq {Lin Lout : ℕ} (A : ZeroErrTorusAlgo m G Lin Lout)
    (x : TorusVertex m → (Fin Lin → G)) (t : Fin A.Tsteps) :
    A.runMsg x t = A.enc t (x (A.sched t).1) (fun s => A.runMsg x s.1) := by
  conv_lhs => rw [runMsg]

/-- Decoded output of vertex `v`. -/
def output {Lin Lout : ℕ} (A : ZeroErrTorusAlgo m G Lin Lout)
    (x : TorusVertex m → (Fin Lin → G)) (v : TorusVertex m) : Fin Lout → G :=
  A.dec v (x v) (fun s => A.runMsg x s.1)

/-- Total bits sent on link `l`. -/
def linkBits {Lin Lout : ℕ} (A : ZeroErrTorusAlgo m G Lin Lout)
    (l : TorusVertex m × TorusVertex m) : ℝ :=
  ∑ t : Fin A.Tsteps, if A.sched t = l then (A.bitBudget t : ℝ) else 0

/-- Convert a zero-error algorithm computing `fiberProd m S` into a `TorusFiberProtocol` with
    exact zero error and identical `linkBits`. -/
noncomputable def toFiberProtocol {S : Finset (Fin d)} {L : ℕ}
    (A : ZeroErrTorusAlgo m G L L) : TorusFiberProtocol m S G L where
  R := Unit
  rMeas := inferInstance
  μR := MeasureTheory.Measure.dirac ()
  rProb := inferInstance
  Tsteps := A.Tsteps
  sched := A.sched
  sched_mem := A.sched_mem
  Msg := A.Msg
  msgDecEq := A.msgDecEq
  bitCode := fun t => StepBitCode.fixed (A.bitBudget t) (A.msgFintype t) (A.card_le_pow t)
  enc := fun t x recv _ => A.enc t x recv
  dec := fun v x recv _ => A.dec v x recv
  dec_meas := fun _ _ => MeasurableSet.of_discrete
  stepBits_meas := fun _ _ => measurable_const
  stepBits_integrable := fun _ => by
    simp only [StepBitCode.stepBitsAt_fixed]
    exact MeasureTheory.integrable_const _

lemma toFiberProtocol_errProb_zero {S : Finset (Fin d)} {L : ℕ}
    (A : ZeroErrTorusAlgo m G L L)
    (hcorr : ∀ x v, A.output x v = fiberProd m S x v) (v : TorusVertex m) :
    (A.toFiberProtocol (S := S)).errProb v = 0 := by
  have hrun : ∀ x t, (A.toFiberProtocol (S := S)).runMsg x () t = A.runMsg x t := by
    intro x t
    suffices ∀ k (t : Fin A.Tsteps), t.val = k →
        (A.toFiberProtocol (S := S)).runMsg x () t = A.runMsg x t from this t.val t rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht
      unfold TorusFiberProtocol.runMsg
      dsimp only [toFiberProtocol]
      rw [torusRunMsg.eq_1, runMsg_eq]
      change A.enc t (x (A.sched t).1) (fun s => (A.toFiberProtocol (S := S)).runMsg x () s.1) =
        A.enc t (x (A.sched t).1) (fun s => A.runMsg x s.1)
      congr 1; funext s; exact ih s.1.val (ht ▸ s.2.1) s.1 rfl
  have hdec : ∀ x, (A.toFiberProtocol (S := S)).decoded v x () = fiberProd m S x v := by
    intro x
    rw [← hcorr x v]
    unfold TorusFiberProtocol.decoded output toFiberProtocol
    dsimp only
    congr 1; funext s; exact hrun x s.1
  have herrAt : (A.toFiberProtocol (S := S)).errProbAt v () = 0 := by
    unfold TorusFiberProtocol.errProbAt
    simp [hdec]
  unfold TorusFiberProtocol.errProb
  change ∫ r, (A.toFiberProtocol (S := S)).errProbAt v r ∂MeasureTheory.Measure.dirac () = 0
  simp [herrAt]

lemma toFiberProtocol_linkBits {S : Finset (Fin d)} {L : ℕ}
    (A : ZeroErrTorusAlgo m G L L) (l : TorusVertex m × TorusVertex m) :
    (A.toFiberProtocol (S := S)).linkBits l = A.linkBits l := by
  unfold TorusFiberProtocol.linkBits TorusFiberProtocol.stepBitsAt linkBits toFiberProtocol
  dsimp only
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [StepBitCode.stepBitsAt_fixed, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul]

/-- Zero-step identity algorithm (e.g. for `S = ∅` or `L = 0`). -/
def idAlgo (L : ℕ) : ZeroErrTorusAlgo m G L L where
  Tsteps := 0
  sched := Fin.elim0
  sched_mem := fun t => Fin.elim0 t
  Msg := fun t => Fin.elim0 t
  msgFintype := fun t => Fin.elim0 t
  msgDecEq := fun t => Fin.elim0 t
  bitBudget := Fin.elim0
  card_le_pow := fun t => Fin.elim0 t
  enc := fun t => Fin.elim0 t
  dec := fun _ x _ => x

lemma idAlgo_output (L : ℕ) (x : TorusVertex m → (Fin L → G)) (v : TorusVertex m) :
    (idAlgo (m := m) (G := G) L).output x v = x v := rfl

lemma idAlgo_linkBits (L : ℕ) (l : TorusVertex m × TorusVertex m) :
    (idAlgo (m := m) (G := G) L).linkBits l = 0 := by
  unfold linkBits idAlgo
  exact Fin.sum_univ_zero _

/-- Sequential composition `A >>> B`: run `A` first, then run `B` on `A`'s decoded outputs. -/
def seqComp {L1 L2 L3 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L2) (B : ZeroErrTorusAlgo m G L2 L3) :
    ZeroErrTorusAlgo m G L1 L3 where
  Tsteps := A.Tsteps + B.Tsteps
  sched := fun t =>
    if h : t.val < A.Tsteps then A.sched ⟨t.val, h⟩
    else B.sched ⟨t.val - A.Tsteps, by omega⟩
  sched_mem := fun t => by
    split_ifs with h
    · exact A.sched_mem _
    · exact B.sched_mem _
  Msg := fun t =>
    if h : t.val < A.Tsteps then A.Msg ⟨t.val, h⟩
    else B.Msg ⟨t.val - A.Tsteps, by omega⟩
  msgFintype := fun t => by split_ifs <;> infer_instance
  msgDecEq := fun t => by split_ifs <;> infer_instance
  bitBudget := fun t =>
    if h : t.val < A.Tsteps then A.bitBudget ⟨t.val, h⟩
    else B.bitBudget ⟨t.val - A.Tsteps, by omega⟩
  card_le_pow := fun t => by
    split_ifs with h
    · exact A.card_le_pow _
    · exact B.card_le_pow _
  enc := fun t xv recv =>
    if h : t.val < A.Tsteps then
      let tA : Fin A.Tsteps := ⟨t.val, h⟩
      have hmsg : (if h' : t.val < A.Tsteps then A.Msg ⟨t.val, h'⟩ else B.Msg ⟨t.val - A.Tsteps, by omega⟩) =
          A.Msg tA := dif_pos h
      hmsg ▸ A.enc tA xv (fun s =>
        let s' : Fin (A.Tsteps + B.Tsteps) := ⟨s.1.val, Nat.lt_add_right _ s.1.isLt⟩
        have hs_lt : s'.val < t.val := s.2.1
        have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
            else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = A.Msg s.1 := dif_pos s.1.isLt
        hmsg_s ▸ recv ⟨s', hs_lt, by simp only [s', s.1.isLt, h, ↓reduceDIte]; exact s.2.2⟩)
    else
      let tB : Fin B.Tsteps := ⟨t.val - A.Tsteps, by omega⟩
      let v := (B.sched tB).1
      -- Reconstruct `A`'s output at `v` using received messages from steps `< A.Tsteps`!
      let yv : Fin L2 → G := A.dec v xv (fun s =>
        let s' : Fin (A.Tsteps + B.Tsteps) := ⟨s.1.val, Nat.lt_add_right _ s.1.isLt⟩
        have hs_lt : s'.val < t.val := by have := s.1.isLt; dsimp only [s']; omega
        have hs_dst : (if h' : s'.val < A.Tsteps then A.sched ⟨s'.val, h'⟩
            else B.sched ⟨s'.val - A.Tsteps, by omega⟩).2 =
            (if h' : t.val < A.Tsteps then A.sched ⟨t.val, h'⟩
            else B.sched ⟨t.val - A.Tsteps, by omega⟩).1 := by
          simp only [s', s.1.isLt, h, ↓reduceDIte]; exact s.2
        have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
            else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = A.Msg s.1 := dif_pos s.1.isLt
        hmsg_s ▸ recv ⟨s', hs_lt, hs_dst⟩)
      have hmsg : (if h' : t.val < A.Tsteps then A.Msg ⟨t.val, h'⟩ else B.Msg ⟨t.val - A.Tsteps, by omega⟩) =
          B.Msg tB := dif_neg h
      hmsg ▸ B.enc tB yv (fun s =>
        let s' : Fin (A.Tsteps + B.Tsteps) := ⟨A.Tsteps + s.1.val, Nat.add_lt_add_left s.1.isLt _⟩
        have hs_nlt : ¬ (s'.val < A.Tsteps) := by simp [s']
        have hs_lt : s'.val < t.val := by have := s.2.1; dsimp only [s', tB] at *; omega
        have hs_sub : s'.val - A.Tsteps = s.1.val := by simp [s']
        have hs_dst : (if h' : s'.val < A.Tsteps then A.sched ⟨s'.val, h'⟩
            else B.sched ⟨s'.val - A.Tsteps, by omega⟩).2 =
            (if h' : t.val < A.Tsteps then A.sched ⟨t.val, h'⟩
            else B.sched ⟨t.val - A.Tsteps, by omega⟩).1 := by
          simp only [hs_nlt, h, ↓reduceDIte]
          have : (⟨s'.val - A.Tsteps, by dsimp only [s']; have := s.1.isLt; omega⟩ : Fin B.Tsteps) = s.1 := Fin.ext hs_sub
          rw [this]; exact s.2.2
        have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
            else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = B.Msg s.1 := by
          rw [dif_neg hs_nlt]
          have : (⟨s'.val - A.Tsteps, by dsimp only [s']; have := s.1.isLt; omega⟩ : Fin B.Tsteps) = s.1 := Fin.ext hs_sub
          rw [this]
        hmsg_s ▸ recv ⟨s', hs_lt, hs_dst⟩)
  dec := fun v xv recv =>
    let yv : Fin L2 → G := A.dec v xv (fun s =>
      let s' : Fin (A.Tsteps + B.Tsteps) := ⟨s.1.val, Nat.lt_add_right _ s.1.isLt⟩
      have hs_dst : (if h' : s'.val < A.Tsteps then A.sched ⟨s'.val, h'⟩
          else B.sched ⟨s'.val - A.Tsteps, by omega⟩).2 = v := by
        simp only [s', s.1.isLt, ↓reduceDIte]; exact s.2
      have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
          else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = A.Msg s.1 := dif_pos s.1.isLt
      hmsg_s ▸ recv ⟨s', hs_dst⟩)
    B.dec v yv (fun s =>
      let s' : Fin (A.Tsteps + B.Tsteps) := ⟨A.Tsteps + s.1.val, Nat.add_lt_add_left s.1.isLt _⟩
      have hs_nlt : ¬ (s'.val < A.Tsteps) := by simp [s']
      have hs_sub : s'.val - A.Tsteps = s.1.val := by simp [s']
      have hs_dst : (if h' : s'.val < A.Tsteps then A.sched ⟨s'.val, h'⟩
          else B.sched ⟨s'.val - A.Tsteps, by omega⟩).2 = v := by
        simp only [hs_nlt, ↓reduceDIte]
        have : (⟨s'.val - A.Tsteps, by have := s.1.isLt; omega⟩ : Fin B.Tsteps) = s.1 := Fin.ext hs_sub
        rw [this]; exact s.2
      have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
          else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = B.Msg s.1 := by
        rw [dif_neg hs_nlt]
        have : (⟨s'.val - A.Tsteps, by have := s.1.isLt; omega⟩ : Fin B.Tsteps) = s.1 := Fin.ext hs_sub
        rw [this]
      hmsg_s ▸ recv ⟨s', hs_dst⟩)

lemma seqComp_linkBits {L1 L2 L3 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L2) (B : ZeroErrTorusAlgo m G L2 L3)
    (l : TorusVertex m × TorusVertex m) :
    (seqComp A B).linkBits l = A.linkBits l + B.linkBits l := by
  unfold linkBits seqComp
  dsimp only
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => by simp [t.isLt]
  · refine Finset.sum_congr rfl fun t _ => by
      have hnot : ¬ (A.Tsteps + t.val < A.Tsteps) := by omega
      simp [hnot]

private lemma seqComp_sched_lt {L1 L2 L3 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L2) (B : ZeroErrTorusAlgo m G L2 L3)
    (tA : Fin A.Tsteps) :
    (seqComp A B).sched ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.sched tA := by
  dsimp only [seqComp]; rw [dif_pos tA.isLt]

private lemma seqComp_sched_ge {L1 L2 L3 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L2) (B : ZeroErrTorusAlgo m G L2 L3)
    (tB : Fin B.Tsteps) :
    (seqComp A B).sched ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ = B.sched tB := by
  dsimp only [seqComp]
  have hnot : ¬ (A.Tsteps + tB.val < A.Tsteps) := by omega
  rw [dif_neg hnot]
  congr 1; exact Fin.ext (by dsimp only; omega)

lemma seqComp_output {L1 L2 L3 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L2) (B : ZeroErrTorusAlgo m G L2 L3)
    (x : TorusVertex m → (Fin L1 → G)) (v : TorusVertex m) :
    (seqComp A B).output x v = B.output (A.output x) v := by
  have hcast_eq : ∀ {α β : Type} (h1 h2 : α = β) (a : β), h1 ▸ (h2.symm ▸ a) = a := by
    intro α β h1 h2 a; cases h1; rfl
  have hrunA : ∀ (tA : Fin A.Tsteps)
      (heq : (seqComp A B).Msg ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.Msg tA),
      heq ▸ (seqComp A B).runMsg x ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.runMsg x tA := by
    intro tA heq
    suffices ∀ k (tA : Fin A.Tsteps), tA.val = k →
        ∀ (heq : (seqComp A B).Msg ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.Msg tA),
          heq ▸ (seqComp A B).runMsg x ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.runMsg x tA from
      this tA.val tA rfl heq
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro tA hk heq
      rw [runMsg_eq (seqComp A B) x ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩, runMsg_eq A x tA]
      generalize hrm : (seqComp A B).runMsg x = rm
      dsimp only [seqComp]
      simp only [tA.isLt, ↓reduceDIte]
      refine (hcast_eq heq (dif_pos tA.isLt) _).trans ?_
      rw [← hrm]
      congr 1; funext s
      exact ih s.1.val (hk ▸ s.2.1) s.1 rfl _
  have hrunB : ∀ (tB : Fin B.Tsteps)
      (heq : (seqComp A B).Msg ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ = B.Msg tB),
      heq ▸ (seqComp A B).runMsg x ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ =
        B.runMsg (A.output x) tB := by
    intro tB heq
    suffices ∀ k (tB : Fin B.Tsteps), tB.val = k →
        ∀ (heq : (seqComp A B).Msg ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ = B.Msg tB),
          heq ▸ (seqComp A B).runMsg x ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ =
            B.runMsg (A.output x) tB from
      this tB.val tB rfl heq
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro tB hk heq
      rw [runMsg_eq (seqComp A B) x ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩,
        runMsg_eq B (A.output x) tB]
      generalize hrm : (seqComp A B).runMsg x = rm
      have hnot : ¬ (A.Tsteps + tB.val < A.Tsteps) := by omega
      let tB' : Fin B.Tsteps := ⟨A.Tsteps + tB.val - A.Tsteps, by have := tB.isLt; omega⟩
      have hsub : tB' = tB := Fin.ext (by dsimp only [tB']; omega)
      dsimp only [seqComp]
      simp only [hnot, ↓reduceDIte]
      have hcast_B : ∀ {α : Type} (t1 : Fin B.Tsteps) (ht : t1 = tB)
          (heq1 : α = B.Msg tB) (heq2 : α = B.Msg t1) (a : B.Msg t1),
          heq1 ▸ (heq2.symm ▸ a) = ht ▸ a := by
        rintro _ _ rfl heq1 heq2 a; cases heq1; rfl
      refine (hcast_B tB' hsub heq (dif_neg hnot) _).trans ?_
      rw [← hrm]
      have hbody : ∀ (t1 : Fin B.Tsteps) (ht : t1 = tB)
          (yv' : Fin L2 → G) (hyv : yv' = A.output x (B.sched t1).1)
          (recv' : (s : { s : Fin B.Tsteps // s.val < t1.val ∧ (B.sched s).2 = (B.sched t1).1 }) → B.Msg s.1)
          (hrecv : recv' = fun (s : { s : Fin B.Tsteps // s.val < t1.val ∧ (B.sched s).2 = (B.sched t1).1 }) => B.runMsg (A.output x) s.1),
          ht ▸ B.enc t1 yv' recv' = B.enc tB (A.output x (B.sched tB).1) (fun s => B.runMsg (A.output x) s.1) := by
        rintro _ rfl _ rfl _ rfl; rfl
      refine hbody tB' hsub _ ?_ _ ?_
      · unfold output; congr 1
        funext s; exact hrunA s.1 _
      · funext s; exact ih s.1.val (by
          have h1 := s.2.1
          have h2 : tB'.val = tB.val := congrArg Fin.val hsub
          omega) s.1 rfl _
  -- Finish `output`
  unfold output
  generalize hrm : (seqComp A B).runMsg x = rm
  dsimp only [seqComp]
  rw [← hrm]
  congr 1
  · congr 1; funext s; exact hrunA s.1 _
  · funext s; exact hrunB s.1 _

/-! ### 2. 1D Unidirectional Ring Reduce-Scatter and All-Gather Primitives (Appendix A) -/

/-- Step direction on `ZMod (m r)`: `+1` for `dir = true`, `-1` for `dir = false`. -/
def dirStep {n : ℕ} [NeZero n] (dir : Bool) : ZMod n :=
  if dir then 1 else -1

/-- 1D unidirectional Reduce-Scatter along axis `r` in direction `dir`:
    transforms `m_r * c` elements per node (indexed by `ZMod (m r) × Fin c`) into `c` elements
    per node, where node `v` receives the exact `r`-line product of chunk `v r + dirStep dir`.
    Uses `(m_r - 1)` messages of `c` elements on every link in `L_r^{dir}` and `0` elsewhere. -/
noncomputable def reduceScatter1D (hm : ∀ r, 3 ≤ m r) (hG : 2 ≤ Fintype.card G)
    (r : Fin d) (dir : Bool) (c : ℕ) :
    ZeroErrTorusAlgo m G (m r * c) c := by
  classical
  let eV : TorusVertex m ≃ Fin (torusCard m) :=
    (Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))
  let N := torusCard m
  let mr := m r
  -- `mr - 1` rounds, each with `N` node transmissions: total `(mr - 1) * N` steps.
  -- Step `t` has round `q = t.val / N` (`0 ≤ q < mr - 1`) and sender `v = eV.symm (t.val % N)`.
  let σ : ZMod mr := dirStep dir
  let eIdx : ZMod mr × Fin c ≃ Fin (mr * c) :=
    (Equiv.prodCongr (zmodFinEquiv mr) (Equiv.refl (Fin c))).trans finProdFinEquiv
  let eMsg : (Fin c → G) ≃ Fin (Fintype.card (Fin c → G)) := Fintype.equivFin (Fin c → G)
  have hN_pos : 0 < N := by
    rw [show N = Fintype.card (TorusVertex m) from (torusCard_eq_card m).symm]; exact Fintype.card_pos
  -- Helper: given sender `v`, round `q`, find the unique step index `(q, v)`
  let stepOf : (q : Fin (mr - 1)) → TorusVertex m → Fin ((mr - 1) * N) :=
    fun q v => ⟨q.val * N + (eV v).val, by
      have h1 := q.isLt
      have h2 := (eV v).isLt
      nlinarith⟩
  have hstep_div : ∀ q v, (stepOf q v).val / N = q.val := fun q v => by
    simp only [stepOf]
    rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt (eV v).isLt, add_zero]
  have hstep_mod : ∀ q v, (stepOf q v).val % N = (eV v).val := fun q v => by
    simp only [stepOf]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (eV v).isLt]
  refine
    { Tsteps := (mr - 1) * N
      sched := fun t =>
        let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩
        (v, torusStep r dir v)
      sched_mem := fun t => by
        unfold torusLinks torusLinksSub
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
        cases dir
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      Msg := fun _ => Fin (Fintype.card (Fin c → G))
      msgFintype := fun _ => inferInstance
      msgDecEq := fun _ => inferInstance
      bitBudget := fun _ => groupVecBits G c
      card_le_pow := fun _ => by
        rw [Fintype.card_fin]; exact card_fun_le_two_pow_groupVecBits G hG c
      enc := fun t xv recv =>
        eMsg fun j =>
          let q := t.val / N
          let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩
          let chunk : ZMod mr := v r - (q : ZMod mr) * σ
          let myChunk := xv (eIdx (chunk, j))
          if hq : q = 0 then myChunk
          else
            -- Retrieve the message received by `v` in round `q - 1` from `torusStep r (!dir) v`
            let prevV := torusStep r (!dir) v
            have hq_lt : q - 1 < mr - 1 := by
              have hq_lt' : q < mr - 1 := Nat.div_lt_of_lt_mul (by
                calc t.val < (mr - 1) * N := t.isLt
                  _ = N * (mr - 1) := Nat.mul_comm _ _)
              have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
              omega
            let s := stepOf ⟨q - 1, hq_lt⟩ prevV
            have hs_lt : s.val < t.val := by
              have h1 : s.val = (q - 1) * N + (eV prevV).val := rfl
              have h2 : (eV prevV).val < N := (eV prevV).isLt
              have h3 : q * N ≤ t.val := Nat.div_mul_le_self t.val N
              have h4 : (q - 1) * N + N = q * N := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hq)]
              omega
            have hs_dst : (let w := eV.symm ⟨s.val % N, Nat.mod_lt _ hN_pos⟩;
                (w, torusStep r dir w)).2 = v := by
              dsimp only
              have hmod : (⟨s.val % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV prevV :=
                Fin.ext (hstep_mod ⟨q - 1, hq_lt⟩ prevV)
              rw [hmod, eV.symm_apply_apply]
              cases dir
              · exact torusStep_cancel_false_ach r v
              · exact torusStep_cancel_true_ach r v
            eMsg.symm (recv ⟨s, hs_lt, hs_dst⟩) j * myChunk
      dec := fun v xv recv j =>
        let ownChunk : ZMod mr := v r + σ
        let myChunk := xv (eIdx (ownChunk, j))
        let prevV := torusStep r (!dir) v
        have hmr2 : 0 < mr - 1 := by have := hm r; omega
        let s := stepOf ⟨mr - 2, by have := hm r; omega⟩ prevV
        have hs_dst : (let w := eV.symm ⟨s.val % N, Nat.mod_lt _ hN_pos⟩;
            (w, torusStep r dir w)).2 = v := by
          dsimp only
          have hmod : (⟨s.val % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV prevV :=
            Fin.ext (hstep_mod ⟨mr - 2, by have := hm r; omega⟩ prevV)
          rw [hmod, eV.symm_apply_apply]
          cases dir
          · exact torusStep_cancel_false_ach r v
          · exact torusStep_cancel_true_ach r v
        eMsg.symm (recv ⟨s, hs_dst⟩) j * myChunk }

/-- Helper: `dirStep dir * dirStep dir = 1` in `ZMod n`. -/
private lemma dirStep_mul_self {n : ℕ} [NeZero n] (dir : Bool) :
    dirStep (n := n) dir * dirStep dir = 1 := by
  cases dir <;> simp [dirStep]

/-- Helper: `torusStep r dir v` updates coordinate `r` by `+ dirStep dir`. -/
private lemma torusStep_eq_update_dirStep {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (r : Fin d) (dir : Bool) (v : TorusVertex m) :
    torusStep r dir v = Function.update v r (v r + dirStep dir) := by
  cases dir <;> simp [torusStep, dirStep, sub_eq_add_neg]

private lemma torusStep_not_dir {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (r : Fin d) (dir : Bool) (v : TorusVertex m) :
    torusStep r (!dir) v = Function.update v r (v r - dirStep dir) := by
  cases dir <;> simp [torusStep, dirStep, sub_eq_add_neg]

/-- Equivalence `ZMod (m r) × Fin c ≃ Fin (m r * c)` used by 1D ring primitives. -/
def ringChunkEquiv (mr c : ℕ) [NeZero mr] : ZMod mr × Fin c ≃ Fin (mr * c) :=
  (Equiv.prodCongr (zmodFinEquiv mr) (Equiv.refl (Fin c))).trans finProdFinEquiv

/-- Correctness of `reduceScatter1D`: node `v` outputs the exact `r`-line product of chunk
    `v r + dirStep dir`. -/
lemma reduceScatter1D_output (hm : ∀ r, 3 ≤ m r) (hG : 2 ≤ Fintype.card G)
    (r : Fin d) (dir : Bool) (c : ℕ)
    (x : TorusVertex m → (Fin (m r * c) → G)) (v : TorusVertex m) (j : Fin c) :
    (reduceScatter1D (m := m) (G := G) hm hG r dir c).output x v j =
      ∏ t : ZMod (m r), x (Function.update v r t) (ringChunkEquiv (m r) c (v r + dirStep dir, j)) := by
  classical
  let N := torusCard m
  let mr := m r
  let σ : ZMod mr := dirStep dir
  let eV : TorusVertex m ≃ Fin N :=
    (Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))
  have hN_pos : 0 < N := by
    rw [show N = Fintype.card (TorusVertex m) from (torusCard_eq_card m).symm]; exact Fintype.card_pos
  have hlt_step : ∀ (q : ℕ), q < mr - 1 → ∀ w : TorusVertex m, q * N + (eV w).val < (mr - 1) * N := by
    intro q hq w
    have hq1 : q + 1 ≤ mr - 1 := by omega
    calc q * N + (eV w).val < q * N + N := Nat.add_lt_add_left (eV w).isLt _
      _ = (q + 1) * N := by ring
      _ ≤ (mr - 1) * N := Nat.mul_le_mul_right N hq1
  -- Induction on round `q < mr - 1`: at step `(q, w)`, `(Fintype.equivFin _).symm (runMsg x)` carries the partial product
  -- of chunk `w r - q * σ` over `k = 0, ..., q` nodes `w - k * σ`.
  have hround : ∀ (q : ℕ) (hq : q < mr - 1) (w : TorusVertex m),
      (Fintype.equivFin (Fin c → G)).symm ((reduceScatter1D (m := m) (G := G) hm hG r dir c).runMsg x ⟨q * N + (eV w).val, hlt_step q hq w⟩) j =
        ∏ k ∈ Finset.range (q + 1),
          x (Function.update w r (w r - (k : ZMod mr) * σ))
            (ringChunkEquiv mr c (w r - (q : ZMod mr) * σ, j)) := by
    intro q
    induction q with
    | zero =>
      intro hq w
      rw [runMsg_eq]
      generalize hrm : (reduceScatter1D (m := m) (G := G) hm hG r dir c).runMsg x = rm
      have heV_lt : (eV w).val < torusCard m := (eV w).isLt
      have hdiv : (eV w).val / torusCard m = 0 := Nat.div_eq_of_lt heV_lt
      have hmod : (eV w).val % torusCard m = (eV w).val := Nat.mod_eq_of_lt heV_lt
      have hw : ((Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))).symm
          ⟨(eV w).val % torusCard m, Nat.mod_lt _ hN_pos⟩ = w := by
        have : (⟨(eV w).val % torusCard m, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV w := Fin.ext hmod
        exact (congrArg eV.symm this).trans (eV.symm_apply_apply w)
      dsimp only [reduceScatter1D]
      simp only [N, mr, σ, zero_mul, zero_add, hdiv, ↓reduceDIte, Equiv.symm_apply_apply,
        Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero, Function.update_eq_self, hw]
      rfl
    | succ q ih =>
      intro hq w
      rw [runMsg_eq]
      generalize hrm : (reduceScatter1D (m := m) (G := G) hm hG r dir c).runMsg x = rm
      have heV_lt : (eV w).val < torusCard m := (eV w).isLt
      have hdiv : ((q + 1) * torusCard m + (eV w).val) / torusCard m = q + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt heV_lt, add_zero]
      have hmod : ((q + 1) * torusCard m + (eV w).val) % torusCard m = (eV w).val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt heV_lt]
      have hw : ((Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))).symm
          ⟨((q + 1) * torusCard m + (eV w).val) % torusCard m, Nat.mod_lt _ hN_pos⟩ = w := by
        have : (⟨((q + 1) * torusCard m + (eV w).val) % torusCard m, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV w := Fin.ext hmod
        exact (congrArg eV.symm this).trans (eV.symm_apply_apply w)
      dsimp only [reduceScatter1D]
      simp only [N, mr, σ, hdiv, Nat.succ_ne_zero, ↓reduceDIte, Equiv.symm_apply_apply, Nat.add_sub_cancel, hw]
      rw [← hrm]
      have hleft : (Fintype.equivFin (Fin c → G)).symm ((reduceScatter1D (m := m) (G := G) hm hG r dir c).runMsg x
          ⟨(((q + 1) * torusCard m + (eV w).val) / torusCard m - 1) * torusCard m +
            (((Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m)))
              (torusStep r (!dir) (((Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))).symm
                ⟨((q + 1) * torusCard m + (eV w).val) % torusCard m, Nat.mod_lt _ hN_pos⟩))).val,
            by
              have hlt := (((Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m)))
                (torusStep r (!dir) (((Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))).symm
                  ⟨((q + 1) * torusCard m + (eV w).val) % torusCard m, Nat.mod_lt _ hN_pos⟩))).isLt
              rw [hdiv, Nat.add_sub_cancel]
              calc q * torusCard m + _ < q * torusCard m + torusCard m := Nat.add_lt_add_left hlt _
                _ = (q + 1) * torusCard m := by ring
                _ ≤ (m r - 1) * torusCard m := Nat.mul_le_mul_right _ (by have : q + 1 < m r - 1 := hq; omega)⟩) j =
          ∏ k ∈ Finset.range (q + 1),
            x (Function.update (torusStep r (!dir) w) r ((torusStep r (!dir) w) r - (k : ZMod mr) * σ))
              (ringChunkEquiv mr c ((torusStep r (!dir) w) r - (q : ZMod mr) * σ, j)) := by
        refine (congrFun (congrArg (Fintype.equivFin (Fin c → G)).symm
          (congrArg ((reduceScatter1D (m := m) (G := G) hm hG r dir c).runMsg x)
            (Fin.ext (b := ⟨q * N + (eV (torusStep r (!dir) w)).val, hlt_step q (by omega) (torusStep r (!dir) w)⟩)
              (by dsimp only [N, eV]; rw [hdiv, Nat.add_sub_cancel, hw])))) j).trans ?_
        exact ih (by omega) (torusStep r (!dir) w)
      trans ((∏ k ∈ Finset.range (q + 1),
            x (Function.update (torusStep r (!dir) w) r ((torusStep r (!dir) w) r - (k : ZMod mr) * σ))
              (ringChunkEquiv mr c ((torusStep r (!dir) w) r - (q : ZMod mr) * σ, j))) *
          x w (ringChunkEquiv mr c (w r - ((q + 1 : ℕ) : ZMod mr) * σ, j)))
      · exact congrArg (· * _) hleft
      have hprev : torusStep r (!dir) w = Function.update w r (w r - σ) :=
        torusStep_not_dir r dir w
      have hprev_r : (torusStep r (!dir) w) r = w r - σ := by rw [hprev, Function.update_self]
      have hchunk : (torusStep r (!dir) w) r - (q : ZMod mr) * σ =
          w r - ((q + 1 : ℕ) : ZMod mr) * σ := by
        rw [hprev_r]; push_cast; ring
      rw [hchunk]
      -- Combine `∏ k < q + 1` (shifted by `1`) with `k = 0` (`myChunk`)
      conv_rhs => rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_mul, sub_zero, Function.update_eq_self]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      have hupd : Function.update (torusStep r (!dir) w) r
          ((torusStep r (!dir) w) r - (k : ZMod mr) * σ) =
          Function.update w r (w r - ((k + 1 : ℕ) : ZMod mr) * σ) := by
        rw [hprev, Function.update_idem, Function.update_self]
        congr 1; push_cast; ring
      rw [hupd]
  -- Evaluate `output` at `v` using round `q = mr - 2` at `prevV = torusStep r (!dir) v`
  unfold output
  generalize hrm : (reduceScatter1D (m := m) (G := G) hm hG r dir c).runMsg x = rm
  dsimp only [reduceScatter1D]
  rw [← hrm]
  trans ((∏ k ∈ Finset.range (mr - 2 + 1),
      x (Function.update (torusStep r (!dir) v) r ((torusStep r (!dir) v) r - (k : ZMod mr) * σ))
        (ringChunkEquiv mr c ((torusStep r (!dir) v) r - ((mr - 2 : ℕ) : ZMod mr) * σ, j))) *
    x v (ringChunkEquiv mr c (v r + σ, j)))
  · refine congrArg (· * _) ?_
    refine (congrFun (congrArg (Fintype.equivFin (Fin c → G)).symm
      (congrArg ((reduceScatter1D (m := m) (G := G) hm hG r dir c).runMsg x)
        (Fin.ext rfl))) j).trans ?_
    exact hround (mr - 2) (by have := hm r; omega) (torusStep r (!dir) v)
  have hprev : torusStep r (!dir) v = Function.update v r (v r - σ) := torusStep_not_dir r dir v
  have hprev_r : (torusStep r (!dir) v) r = v r - σ := by rw [hprev, Function.update_self]
  have hchunk_eq : (torusStep r (!dir) v) r - ((mr - 2 : ℕ) : ZMod mr) * σ = v r + σ := by
    rw [hprev_r]
    have hm1 : ((mr - 2 : ℕ) : ZMod mr) + 2 = 0 := by
      have : (mr - 2) + 2 = mr := by have := hm r; omega
      have hcast : (((mr - 2) + 2 : ℕ) : ZMod mr) = 0 := by rw [this, ZMod.natCast_self]
      simpa using hcast
    linear_combination -hm1 * σ
  rw [hchunk_eq]
  -- Now LHS is `(∏ k < mr - 1, x(v - (k+1)σ)) * x(v) = ∏ k < mr, x(v - kσ) = ∏ t : ZMod mr, x(update v r t)`!
  have hprod_mr : (∏ k ∈ Finset.range (mr - 1),
      x (Function.update (torusStep r (!dir) v) r ((torusStep r (!dir) v) r - (k : ZMod mr) * σ))
        (ringChunkEquiv mr c (v r + σ, j))) *
      x v (ringChunkEquiv mr c (v r + σ, j)) =
      ∏ k ∈ Finset.range mr,
        x (Function.update v r (v r - (k : ZMod mr) * σ)) (ringChunkEquiv mr c (v r + σ, j)) := by
    have hrange : Finset.range mr = Finset.range ((mr - 1) + 1) := by
      rw [Nat.sub_add_cancel (by have := hm r; omega)]
    conv_rhs => rw [hrange, Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_mul, sub_zero, Function.update_eq_self]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    have hupd : Function.update (torusStep r (!dir) v) r
        ((torusStep r (!dir) v) r - (k : ZMod mr) * σ) =
        Function.update v r (v r - ((k + 1 : ℕ) : ZMod mr) * σ) := by
      rw [hprev, Function.update_idem, Function.update_self]
      congr 1; push_cast; ring
    rw [hupd]
  have hshow : (∏ k ∈ Finset.range (mr - 2 + 1),
      x (Function.update (torusStep r (!dir) v) r ((torusStep r (!dir) v) r - (k : ZMod mr) * σ))
        (ringChunkEquiv mr c (v r + σ, j))) *
      x v (ringChunkEquiv mr c (v r + σ, j)) =
      ∏ k ∈ Finset.range mr,
        x (Function.update v r (v r - (k : ZMod mr) * σ)) (ringChunkEquiv mr c (v r + σ, j)) := by
    have h1 : mr - 2 + 1 = mr - 1 := by have := hm r; omega
    rw [h1]; exact hprod_mr
  rw [hshow]
  -- Bijection `k ∈ range mr ↦ v r - k * σ : ZMod mr`
  refine Finset.prod_bij (fun k _ => v r - (k : ZMod mr) * σ) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k1 hk1 k2 hk2 heq
    have h1 : ((k1 : ZMod mr) - (k2 : ZMod mr)) * σ = 0 := by linear_combination -heq
    have h2 : (k1 : ZMod mr) = (k2 : ZMod mr) := by
      have := congrArg (· * σ) h1
      rw [mul_assoc, dirStep_mul_self, mul_one, zero_mul] at this
      exact sub_eq_zero.mp this
    have hv1 : ((k1 : ZMod mr)).val = k1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk1)]
    have hv2 : ((k2 : ZMod mr)).val = k2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk2)]
    rw [← hv1, ← hv2, h2]
  · intro t _
    let k := ((v r - t) * σ).val
    refine ⟨k, Finset.mem_range.mpr ((v r - t) * σ).val_lt, ?_⟩
    simp only [k, σ, ZMod.natCast_zmod_val, mul_assoc, dirStep_mul_self, mul_one]
    ring
  · intro _ _; rfl

/-- Exact link-bit count of `reduceScatter1D`. -/
lemma reduceScatter1D_linkBits (hm : ∀ r, 3 ≤ m r) (hG : 2 ≤ Fintype.card G)
    (r : Fin d) (dir : Bool) (c : ℕ) (l : TorusVertex m × TorusVertex m) :
    (reduceScatter1D (m := m) (G := G) hm hG r dir c).linkBits l =
      if l.2 = torusStep r dir l.1 then (((m r : ℝ) - 1) * (groupVecBits G c : ℝ)) else 0 := by
  classical
  set N := torusCard m
  set mr := m r
  let eV : TorusVertex m ≃ Fin N :=
    (Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))
  have hN_pos : 0 < N := by
    rw [show N = Fintype.card (TorusVertex m) from (torusCard_eq_card m).symm]; exact Fintype.card_pos
  unfold linkBits reduceScatter1D
  dsimp only
  split_ifs with hl
  · -- `l = (v, torusStep r dir v)`: matches exactly once per round `q ∈ Fin (mr - 1)`!
    have hcount : (Finset.univ.filter (fun t : Fin ((mr - 1) * N) =>
        (let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩; (v, torusStep r dir v)) = l)).card =
        mr - 1 := by
      have hbij : (Finset.univ.filter (fun t : Fin ((mr - 1) * N) =>
          (let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩; (v, torusStep r dir v)) = l)).card =
          (Finset.univ : Finset (Fin (mr - 1))).card := by
        refine Finset.card_bij (fun t _ => ⟨t.val / N, Nat.div_lt_of_lt_mul (by
          calc t.val < (mr - 1) * N := t.isLt
            _ = N * (mr - 1) := Nat.mul_comm _ _)⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t1 ht1 t2 ht2 hdiv
          have h1 := (Prod.mk.inj (Finset.mem_filter.mp ht1).2).1
          have h2 := (Prod.mk.inj (Finset.mem_filter.mp ht2).2).1
          have hmod : t1.val % N = t2.val % N := by
            have := congrArg (fun v => (eV v).val) (h1.trans h2.symm)
            simpa using this
          have hdiv' : t1.val / N = t2.val / N := congrArg Fin.val hdiv
          have hd1 := Nat.div_add_mod t1.val N
          have hd2 := Nat.div_add_mod t2.val N
          exact Fin.ext (by rw [← hd1, ← hd2, hdiv', hmod])
        · intro q _
          refine ⟨⟨q.val * N + (eV l.1).val, by have := q.isLt; have := (eV l.1).isLt; nlinarith⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hmod : (q.val * N + (eV l.1).val) % N = (eV l.1).val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (eV l.1).isLt]
            have hv : eV.symm ⟨(q.val * N + (eV l.1).val) % N, Nat.mod_lt _ hN_pos⟩ = l.1 := by
              have : (⟨(q.val * N + (eV l.1).val) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV l.1 :=
                Fin.ext hmod
              rw [this, eV.symm_apply_apply]
            exact Prod.ext hv (by rw [hv, hl])
          · apply Fin.ext; dsimp only
            rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt (eV l.1).isLt, add_zero]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    calc _ = ∑ t ∈ Finset.univ.filter (fun t : Fin ((mr - 1) * N) =>
            (let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩; (v, torusStep r dir v)) = l),
            (groupVecBits G c : ℝ) := by
          rw [Finset.sum_filter]
      _ = (((mr : ℝ) - 1) * (groupVecBits G c : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcount,
            Nat.cast_sub (by have := hm r; omega : 1 ≤ mr), Nat.cast_one]
  · refine Finset.sum_eq_zero fun t _ => ?_
    have hne : (let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩; (v, torusStep r dir v)) ≠ l := by
      intro heq
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      exact hl (h2.symm.trans (congrArg (torusStep r dir) h1))
    change (if (let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩; (v, torusStep r dir v)) = l
      then (groupVecBits G c : ℝ) else 0) = 0
    exact if_neg hne

/-- 1D unidirectional All-Gather along axis `r` in direction `dir`:
    each node `v` starts with `c` elements (representing chunk `v r + dirStep dir`) and
    broadcasts them around the `r`-line so every node recovers all `m_r * c` elements. -/
noncomputable def allGather1D (hm : ∀ r, 3 ≤ m r) (hG : 2 ≤ Fintype.card G)
    (r : Fin d) (dir : Bool) (c : ℕ) :
    ZeroErrTorusAlgo m G c (m r * c) := by
  classical
  let eV : TorusVertex m ≃ Fin (torusCard m) :=
    (Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))
  let N := torusCard m
  let mr := m r
  let σ : ZMod mr := dirStep dir
  let eIdx := ringChunkEquiv mr c
  let eMsg : (Fin c → G) ≃ Fin (Fintype.card (Fin c → G)) := Fintype.equivFin (Fin c → G)
  have hN_pos : 0 < N := by
    rw [show N = Fintype.card (TorusVertex m) from (torusCard_eq_card m).symm]; exact Fintype.card_pos
  let stepOf : (q : Fin (mr - 1)) → TorusVertex m → Fin ((mr - 1) * N) :=
    fun q v => ⟨q.val * N + (eV v).val, by have := q.isLt; have := (eV v).isLt; nlinarith⟩
  have hstep_mod : ∀ q v, (stepOf q v).val % N = (eV v).val := fun q v => by
    simp only [stepOf]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (eV v).isLt]
  refine
    { Tsteps := (mr - 1) * N
      sched := fun t =>
        let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩
        (v, torusStep r dir v)
      sched_mem := fun t => by
        unfold torusLinks torusLinksSub
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
        cases dir
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      Msg := fun _ => Fin (Fintype.card (Fin c → G))
      msgFintype := fun _ => inferInstance
      msgDecEq := fun _ => inferInstance
      bitBudget := fun _ => groupVecBits G c
      card_le_pow := fun _ => by
        rw [Fintype.card_fin]; exact card_fun_le_two_pow_groupVecBits G hG c
      enc := fun t xv recv =>
        let q := t.val / N
        let v := eV.symm ⟨t.val % N, Nat.mod_lt _ hN_pos⟩
        if hq : q = 0 then eMsg xv
        else
          let prevV := torusStep r (!dir) v
          have hq_lt : q - 1 < mr - 1 := by
            have hq_lt' : q < mr - 1 := Nat.div_lt_of_lt_mul (by
              calc t.val < (mr - 1) * N := t.isLt
                _ = N * (mr - 1) := Nat.mul_comm _ _)
            have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
            omega
          let s := stepOf ⟨q - 1, hq_lt⟩ prevV
          have hs_lt : s.val < t.val := by
            have h1 : s.val = (q - 1) * N + (eV prevV).val := rfl
            have h2 : (eV prevV).val < N := (eV prevV).isLt
            have h3 : q * N ≤ t.val := Nat.div_mul_le_self t.val N
            have h4 : (q - 1) * N + N = q * N := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hq)]
            omega
          have hs_dst : (let w := eV.symm ⟨s.val % N, Nat.mod_lt _ hN_pos⟩;
              (w, torusStep r dir w)).2 = v := by
            dsimp only
            have hmod : (⟨s.val % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV prevV :=
              Fin.ext (hstep_mod ⟨q - 1, hq_lt⟩ prevV)
            rw [hmod, eV.symm_apply_apply]
            cases dir
            · exact torusStep_cancel_false_ach r v
            · exact torusStep_cancel_true_ach r v
          recv ⟨s, hs_lt, hs_dst⟩
      dec := fun v xv recv idx =>
        let kj := eIdx.symm idx
        let k := kj.1
        let j := kj.2
        if hk : k = v r + σ then xv j
        else
          let q := ((v r - k) * σ).val
          have hq_lt : q < mr - 1 := by
            have hlt : q < mr := ((v r - k) * σ).val_lt
            have hne : q ≠ mr - 1 := by
              intro heq
              apply hk
              have hval_neg1 : ((-1 : ZMod mr)).val = mr - 1 := by
                have hcast : ((mr - 1 : ℕ) : ZMod mr) = -1 := by
                  have : ((mr - 1 : ℕ) : ZMod mr) + ((1 : ℕ) : ZMod mr) = 0 := by
                    rw [← Nat.cast_add, Nat.sub_add_cancel (by have := hm r; omega : 1 ≤ mr),
                      ZMod.natCast_self]
                  rw [Nat.cast_one] at this
                  exact eq_neg_of_add_eq_zero_left this
                rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hm r; omega)]
              have hzm : (v r - k) * σ = -1 := by
                rw [← ZMod.natCast_zmod_val ((v r - k) * σ)]
                change (q : ZMod mr) = -1
                rw [heq, ← hval_neg1, ZMod.natCast_zmod_val]
              have := congrArg (· * σ) hzm
              rw [mul_assoc, dirStep_mul_self, mul_one] at this
              linear_combination -this
            omega
          let prevV := torusStep r (!dir) v
          let s := stepOf ⟨q, hq_lt⟩ prevV
          have hs_dst : (let w := eV.symm ⟨s.val % N, Nat.mod_lt _ hN_pos⟩;
              (w, torusStep r dir w)).2 = v := by
            dsimp only
            have hmod : (⟨s.val % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV prevV :=
              Fin.ext (hstep_mod ⟨q, hq_lt⟩ prevV)
            rw [hmod, eV.symm_apply_apply]
            cases dir
            · exact torusStep_cancel_false_ach r v
            · exact torusStep_cancel_true_ach r v
          eMsg.symm (recv ⟨s, hs_dst⟩) j }

/-- Correctness of `allGather1D`: node `v` recovers `y (Function.update v r (k - σ)) j` at
    index `(k, j)`. -/
lemma allGather1D_output (hm : ∀ r, 3 ≤ m r) (hG : 2 ≤ Fintype.card G)
    (r : Fin d) (dir : Bool) (c : ℕ)
    (y : TorusVertex m → (Fin c → G)) (v : TorusVertex m) (k : ZMod (m r)) (j : Fin c) :
    (allGather1D (m := m) (G := G) hm hG r dir c).output y v (ringChunkEquiv (m r) c (k, j)) =
      y (Function.update v r (k - dirStep dir)) j := by
  classical
  let N := torusCard m
  let mr := m r
  let σ : ZMod mr := dirStep dir
  let eV : TorusVertex m ≃ Fin N :=
    (Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))
  have hN_pos : 0 < N := by
    rw [show N = Fintype.card (TorusVertex m) from (torusCard_eq_card m).symm]; exact Fintype.card_pos
  have hlt_step : ∀ (q : ℕ), q < mr - 1 → ∀ w : TorusVertex m, q * N + (eV w).val < (mr - 1) * N := by
    intro q hq w
    have hq1 : q + 1 ≤ mr - 1 := by omega
    calc q * N + (eV w).val < q * N + N := Nat.add_lt_add_left (eV w).isLt _
      _ = (q + 1) * N := by ring
      _ ≤ (mr - 1) * N := Nat.mul_le_mul_right N hq1
  -- Induction on round `q < mr - 1`: at step `(q, w)`, `(Fintype.equivFin _).symm (runMsg y)` equals `y (update w r (w r - q * σ))`.
  have hround : ∀ (q : ℕ) (hq : q < mr - 1) (w : TorusVertex m),
      (Fintype.equivFin (Fin c → G)).symm ((allGather1D (m := m) (G := G) hm hG r dir c).runMsg y ⟨q * N + (eV w).val, hlt_step q hq w⟩) =
        y (Function.update w r (w r - (q : ZMod mr) * σ)) := by
    intro q
    induction q with
    | zero =>
      intro hq w
      rw [runMsg_eq]
      generalize hrm : (allGather1D (m := m) (G := G) hm hG r dir c).runMsg y = rm
      have heV_lt : (eV w).val < torusCard m := (eV w).isLt
      have hdiv : (eV w).val / torusCard m = 0 := Nat.div_eq_of_lt heV_lt
      have hmod : (eV w).val % torusCard m = (eV w).val := Nat.mod_eq_of_lt heV_lt
      have hw : ((Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))).symm
          ⟨(eV w).val % torusCard m, Nat.mod_lt _ hN_pos⟩ = w := by
        have : (⟨(eV w).val % torusCard m, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV w := Fin.ext hmod
        exact (congrArg eV.symm this).trans (eV.symm_apply_apply w)
      dsimp only [allGather1D]
      simp only [N, mr, σ, zero_mul, zero_add, hdiv, ↓reduceDIte, hw, Equiv.symm_apply_apply,
        Nat.cast_zero, sub_zero, Function.update_eq_self]
    | succ q ih =>
      intro hq w
      rw [runMsg_eq]
      generalize hrm : (allGather1D (m := m) (G := G) hm hG r dir c).runMsg y = rm
      have heV_lt : (eV w).val < torusCard m := (eV w).isLt
      have hdiv : ((q + 1) * torusCard m + (eV w).val) / torusCard m = q + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt heV_lt, add_zero]
      have hmod : ((q + 1) * torusCard m + (eV w).val) % torusCard m = (eV w).val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt heV_lt]
      have hw : ((Fintype.equivFin (TorusVertex m)).trans (finCongr (torusCard_eq_card m))).symm
          ⟨((q + 1) * torusCard m + (eV w).val) % torusCard m, Nat.mod_lt _ hN_pos⟩ = w := by
        have : (⟨((q + 1) * torusCard m + (eV w).val) % torusCard m, Nat.mod_lt _ hN_pos⟩ : Fin N) = eV w := Fin.ext hmod
        exact (congrArg eV.symm this).trans (eV.symm_apply_apply w)
      dsimp only [allGather1D]
      simp only [N, mr, σ, hdiv, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hw]
      rw [← hrm]
      trans (Fintype.equivFin (Fin c → G)).symm ((allGather1D (m := m) (G := G) hm hG r dir c).runMsg y
        ⟨q * N + (eV (torusStep r (!dir) w)).val, hlt_step q (by omega) (torusStep r (!dir) w)⟩)
      · congr 2; apply Fin.ext; dsimp only [N, eV]; rw [hdiv, Nat.add_sub_cancel, hw]
      · rw [ih (by omega) (torusStep r (!dir) w)]
        have hprev : torusStep r (!dir) w = Function.update w r (w r - σ) := torusStep_not_dir r dir w
        rw [hprev, Function.update_idem, Function.update_self]
        congr 2; push_cast; ring
  unfold output
  generalize hrm : (allGather1D (m := m) (G := G) hm hG r dir c).runMsg y = rm
  dsimp only [allGather1D]
  rw [← hrm]
  simp only [Equiv.symm_apply_apply]
  split_ifs with hk
  · subst hk
    simp only [add_sub_cancel_right, Function.update_eq_self]
  · set q := ((v r - k) * σ).val
    have hq_lt : q < mr - 1 := by
      have hlt : q < mr := ((v r - k) * σ).val_lt
      have hne : q ≠ mr - 1 := by
        intro heq; apply hk
        have hval_neg1 : ((-1 : ZMod mr)).val = mr - 1 := by
          have hcast : ((mr - 1 : ℕ) : ZMod mr) = -1 := by
            have : ((mr - 1 : ℕ) : ZMod mr) + ((1 : ℕ) : ZMod mr) = 0 := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by have := hm r; omega : 1 ≤ mr), ZMod.natCast_self]
            rw [Nat.cast_one] at this; exact eq_neg_of_add_eq_zero_left this
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hm r; omega)]
        have hzm : (v r - k) * σ = -1 := by
          rw [← ZMod.natCast_zmod_val ((v r - k) * σ)]; change (q : ZMod mr) = -1
          rw [heq, ← hval_neg1, ZMod.natCast_zmod_val]
        have := congrArg (· * σ) hzm
        rw [mul_assoc, dirStep_mul_self, mul_one] at this; linear_combination -this
      omega
    trans (Fintype.equivFin (Fin c → G)).symm ((allGather1D (m := m) (G := G) hm hG r dir c).runMsg y
      ⟨q * N + (eV (torusStep r (!dir) v)).val, hlt_step q hq_lt (torusStep r (!dir) v)⟩) j
    · exact congrFun (congrArg (Fintype.equivFin (Fin c → G)).symm
        (congrArg ((allGather1D (m := m) (G := G) hm hG r dir c).runMsg y)
          (Fin.ext (by dsimp only [N, eV, q]; simp only [Equiv.symm_apply_apply]; rfl)))) j
    · rw [hround q hq_lt (torusStep r (!dir) v)]
      have hprev : torusStep r (!dir) v = Function.update v r (v r - σ) := torusStep_not_dir r dir v
      rw [hprev, Function.update_idem, Function.update_self]
      have hcoord : v r - σ - (q : ZMod mr) * σ = k - σ := by
        simp only [q, ZMod.natCast_zmod_val]
        rw [mul_assoc, dirStep_mul_self, mul_one]; ring
      rw [hcoord]

/-- Exact link-bit count of `allGather1D`. -/
lemma allGather1D_linkBits (hm : ∀ r, 3 ≤ m r) (hG : 2 ≤ Fintype.card G)
    (r : Fin d) (dir : Bool) (c : ℕ) (l : TorusVertex m × TorusVertex m) :
    (allGather1D (m := m) (G := G) hm hG r dir c).linkBits l =
      if l.2 = torusStep r dir l.1 then (((m r : ℝ) - 1) * (groupVecBits G c : ℝ)) else 0 := by
  have heq : (allGather1D (m := m) (G := G) hm hG r dir c).linkBits l =
      (reduceScatter1D (m := m) (G := G) hm hG r dir c).linkBits l := rfl
  rw [heq]
  exact reduceScatter1D_linkBits hm hG r dir c l

/-! ### 3. Reindexing, Parallel Composition, and Hierarchical Ring Composition -/

/-- Reindex input and output vector lengths of a `ZeroErrTorusAlgo` along `h : L1 = L2`. -/
def castLen {L1 L2 : ℕ} (h : L1 = L2) (A : ZeroErrTorusAlgo m G L1 L1) :
    ZeroErrTorusAlgo m G L2 L2 :=
  h ▸ A

lemma castLen_output {L1 L2 : ℕ} (h : L1 = L2) (A : ZeroErrTorusAlgo m G L1 L1)
    {S : Finset (Fin d)} (hcorr : ∀ x v, A.output x v = fiberProd m S x v)
    (x : TorusVertex m → (Fin L2 → G)) (v : TorusVertex m) :
    (castLen h A).output x v = fiberProd m S x v := by
  subst h; exact hcorr x v

lemma castLen_linkBits {L1 L2 : ℕ} (h : L1 = L2) (A : ZeroErrTorusAlgo m G L1 L1)
    (l : TorusVertex m × TorusVertex m) :
    (castLen h A).linkBits l = A.linkBits l := by
  subst h; rfl

/-- Natural-number sub-torus size `M_S = ∏_{r ∈ S} m_r`. -/
def subtorusCard {d : ℕ} (m : Fin d → ℕ) (S : Finset (Fin d)) : ℕ :=
  ∏ r ∈ S, m r

lemma subtorusCard_cast {d : ℕ} (m : Fin d → ℕ) (S : Finset (Fin d)) :
    (subtorusCard m S : ℝ) = axisProd m S := by
  unfold subtorusCard axisProd; exact Nat.cast_prod _ _

/-- **Hierarchical Unidirectional-Ring All-Reduce (Appendix A):**
    For any axis subset `S ⊆ Fin d`, any permutation `σ ∈ S_d`, any direction choice
    `dir : Fin d → Bool`, and any block multiplicity `c : ℕ`, there exists a zero-error
    algorithm `A` on `subtorusCard m S * c` group elements computing `fiberProd m S` with
    per-link bit count on `l = (v, torusStep r b v)` equal to
    `2 * (m_r - 1) * ⌈(M_{S \ permPrefixIn S σ r} * c) * log₂ |G|⌉` if `r ∈ S ∧ b = dir r`,
    and `0` otherwise. -/
theorem hierRing_exists (hm : ∀ r, 3 ≤ m r) (hG : 2 ≤ Fintype.card G)
    (σ : Equiv.Perm (Fin d)) (dir : Fin d → Bool) (S : Finset (Fin d)) (c : ℕ) :
    ∃ A : ZeroErrTorusAlgo m G (subtorusCard m S * c) (subtorusCard m S * c),
      (∀ x v, A.output x v = fiberProd m S x v) ∧
      (∀ (r : Fin d) (b : Bool) (v : TorusVertex m),
        A.linkBits (v, torusStep r b v) =
          if r ∈ S ∧ b = dir r then
            2 * ((m r : ℝ) - 1) *
              (groupVecBits G (subtorusCard m (S \ permPrefixIn S σ r) * c) : ℝ)
          else 0) := by
  classical
  -- Strong induction on `n = S.card`
  suffices ∀ (n : ℕ) (S : Finset (Fin d)), S.card = n →
      ∃ A : ZeroErrTorusAlgo m G (subtorusCard m S * c) (subtorusCard m S * c),
        (∀ x v, A.output x v = fiberProd m S x v) ∧
        (∀ (r : Fin d) (b : Bool) (v : TorusVertex m),
          A.linkBits (v, torusStep r b v) =
            if r ∈ S ∧ b = dir r then
              2 * ((m r : ℝ) - 1) *
                (groupVecBits G (subtorusCard m (S \ permPrefixIn S σ r) * c) : ℝ)
            else 0) from this S.card S rfl
  intro n
  induction n with
  | zero =>
    intro S hcard
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hSe
    refine ⟨idAlgo (subtorusCard m ∅ * c), fun x v => ?_, fun r b v => ?_⟩
    · rw [idAlgo_output]
      funext j
      unfold fiberProd torusFiber
      have hsing : Finset.univ.filter (fun u : TorusVertex m => ∀ r, r ∉ (∅ : Finset (Fin d)) → u r = v r) = {v} := by
        ext u; simp [funext_iff]
      rw [hsing, Finset.prod_singleton]
    · simp [idAlgo_linkBits]
  | succ k ih =>
    intro S hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- Pick `r1 ∈ S` with minimum `(σ.symm r1).val`
    obtain ⟨r1, hr1S, hr1_min⟩ := Finset.exists_min_image S (fun r => (σ.symm r).val) hSne
    let S' := S.erase r1
    have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hr1S, hcard]; omega
    obtain ⟨A', hA'_corr, hA'_bits⟩ := ih S' hS'_card
    have hcard_eq : m r1 * (subtorusCard m S' * c) = subtorusCard m S * c := by
      unfold subtorusCard S'
      rw [← mul_assoc, Finset.mul_prod_erase S m hr1S]
    let W' := subtorusCard m S' * c
    let RS := reduceScatter1D (m := m) (G := G) hm hG r1 (dir r1) W'
    let AG := allGather1D (m := m) (G := G) hm hG r1 (dir r1) W'
    let A0 : ZeroErrTorusAlgo m G (m r1 * W') (m r1 * W') := seqComp (seqComp RS A') AG
    let A : ZeroErrTorusAlgo m G (subtorusCard m S * c) (subtorusCard m S * c) :=
      castLen hcard_eq A0
    -- Verify correctness of `A0`
    have hA0_corr : ∀ x v, A0.output x v = fiberProd m S x v := by
      intro x v
      -- Every `idx : Fin (m r1 * W')` is `ringChunkEquiv (m r1) W' (k, j)`
      funext idx
      have hidx : idx = ringChunkEquiv (m r1) W' ((ringChunkEquiv (m r1) W').symm idx) :=
        ((ringChunkEquiv (m r1) W').apply_symm_apply idx).symm
      set kj := (ringChunkEquiv (m r1) W').symm idx
      rw [hidx, ← Prod.eta kj]
      dsimp only [A0, AG]
      rw [seqComp_output, allGather1D_output, seqComp_output, hA'_corr]
      unfold fiberProd
      -- Every `u ∈ torusFiber m S' (update v r1 (kj.1 - σ1))` has `u r1 = kj.1 - σ1`,
      -- so `u r1 + σ1 = kj.1`!
      have hinner : ∀ u ∈ torusFiber m S' (Function.update v r1 (kj.1 - dirStep (dir r1))),
          RS.output x u kj.2 =
            ∏ t : ZMod (m r1), x (Function.update u r1 t) (ringChunkEquiv (m r1) W' (kj.1, kj.2)) := by
        intro u hu
        rw [reduceScatter1D_output]
        have hur1 : u r1 = kj.1 - dirStep (dir r1) := by
          have hnot : r1 ∉ S' := Finset.notMem_erase r1 S
          have h := (Finset.mem_filter.mp hu).2 r1 hnot
          simpa using h
        rw [hur1, sub_add_cancel]
      rw [Finset.prod_congr rfl hinner]
      -- Combine `∏ u ∈ torusFiber m S' v', ∏ t : ZMod (m r1), x (update u r1 t) = ∏ w ∈ torusFiber m S v, x w`
      rw [← Finset.prod_product']
      refine Finset.prod_bij (fun ut _ => Function.update ut.1 r1 ut.2) ?_ ?_ ?_ ?_
      · intro ut hut
        have hu := (Finset.mem_product.mp hut).1
        simp only [torusFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        intro r hrS
        have hrr1 : r ≠ r1 := fun h => hrS (h ▸ hr1S)
        have hrS' : r ∉ S' := fun h => hrS (Finset.mem_of_mem_erase h)
        rw [Function.update_of_ne hrr1, hu r hrS', Function.update_of_ne hrr1]
      · intro a ha b hb heq
        have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
        have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
        apply Prod.ext
        · funext r
          by_cases hrr1 : r = r1
          · subst hrr1
            have hnot : r ∉ S' := Finset.notMem_erase r S
            rw [ha1 r hnot, hb1 r hnot]
          · have h := congrFun heq r
            simpa [Function.update_of_ne hrr1] using h
        · have h := congrFun heq r1
          simpa using h
      · intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        refine ⟨(Function.update w r1 (kj.1 - dirStep (dir r1)), w r1), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
          simp only [torusFiber, Finset.mem_filter, Finset.mem_univ, true_and]
          intro r hrS'
          by_cases hrr1 : r = r1
          · subst hrr1; simp
          · have hrS : r ∉ S := fun h => hrS' (Finset.mem_erase.mpr ⟨hrr1, h⟩)
            rw [Function.update_of_ne hrr1, Function.update_of_ne hrr1, hw' r hrS]
        · simp
      · intro _ _; rfl
    -- Verify link bits of `A`
    refine ⟨A, castLen_output hcard_eq A0 hA0_corr, fun r b v => ?_⟩
    rw [castLen_linkBits]
    dsimp only [A0, RS, AG]
    rw [seqComp_linkBits, seqComp_linkBits, reduceScatter1D_linkBits, allGather1D_linkBits, hA'_bits]
    have hstep_iff : torusStep r b v = torusStep r1 (dir r1) v ↔ r = r1 ∧ b = dir r1 := by
      constructor
      · intro h
        by_cases hrr1 : r = r1
        · subst hrr1
          refine ⟨rfl, ?_⟩
          cases hb : b <;> cases hd : dir r
          · rfl
          · exfalso; rw [hb, hd] at h; exact torusStep_ne_dir_ach hm r v h
          · exfalso; rw [hb, hd] at h; exact torusStep_ne_dir_ach hm r v h.symm
          · rfl
        · exfalso
          have hv := congrFun h r1
          simp only [torusStep, Function.update_self, Function.update_of_ne (Ne.symm hrr1)] at hv
          cases hd : dir r1
          · rw [hd] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
            have h1 : (1 : ZMod (m r1)) = 0 := by linear_combination hv
            have h1v : (1 : ZMod (m r1)).val = 1 := by
              rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := hm r1; omega)]
            rw [h1, ZMod.val_zero] at h1v; omega
          · rw [hd] at hv; simp only [↓reduceIte] at hv
            have h1 : (1 : ZMod (m r1)) = 0 := by linear_combination -hv
            have h1v : (1 : ZMod (m r1)).val = 1 := by
              rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := hm r1; omega)]
            rw [h1, ZMod.val_zero] at h1v; omega
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [hstep_iff]
    by_cases hrr1 : r = r1
    · subst hrr1
      have hnotS' : r ∉ S' := Finset.notMem_erase r S
      have hpref_r1 : permPrefixIn S σ r = {r} := by
        ext t; simp only [permPrefixIn, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨htS, hle⟩
          have hge := hr1_min t htS
          have heq : (σ.symm t).val = (σ.symm r).val := le_antisymm hle hge
          exact σ.symm.injective (Fin.ext heq)
        · rintro rfl; exact ⟨hr1S, le_rfl⟩
      have hsdiff : S \ permPrefixIn S σ r = S' := by
        rw [hpref_r1]; ext t; simp [S', Finset.mem_sdiff, Finset.mem_erase, and_comm]
      by_cases hb : b = dir r
      · subst hb; simp only [hr1S, hnotS', hsdiff, W', eq_self_iff_true, and_self, true_and, false_and, ↓reduceIte, add_zero]; ring
      · simp only [hr1S, hnotS', hb, eq_self_iff_true, true_and, and_false, false_and, ↓reduceIte, add_zero]
    · have hmem_iff : r ∈ S' ↔ r ∈ S := Finset.mem_erase.trans (and_iff_right hrr1)
      by_cases hrS : r ∈ S
      · have hpref_eq' : S' \ permPrefixIn S' σ r = S \ permPrefixIn S σ r := by
          ext t
          simp only [S', permPrefixIn, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨⟨ht1, htS⟩, hnot⟩
            refine ⟨htS, fun h => hnot ⟨⟨ht1, h.1⟩, h.2⟩⟩
          · rintro ⟨htS, hnot⟩
            have htr1 : t ≠ r1 := fun h => by subst h; exact hnot ⟨hr1S, hr1_min r hrS⟩
            exact ⟨⟨htr1, htS⟩, fun h => hnot ⟨h.1.2, h.2⟩⟩
        by_cases hb : b = dir r
        · subst hb; simp only [hrr1, hrS, hmem_iff.mpr hrS, hpref_eq', and_self, false_and, ↓reduceIte, zero_add, add_zero]
        · simp only [hrr1, hrS, hb, and_false, false_and, ↓reduceIte, add_zero]
      · simp only [hrr1, hrS, hmem_iff.not.mpr hrS, false_and, ↓reduceIte, add_zero]

/-- Parallel composition of two zero-error `S`-fiber algorithms on `L1` and `L2` instances. -/
def parComp2 {S : Finset (Fin d)} {L1 L2 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L1) (B : ZeroErrTorusAlgo m G L2 L2) :
    ZeroErrTorusAlgo m G (L1 + L2) (L1 + L2) where
  Tsteps := A.Tsteps + B.Tsteps
  sched := fun t =>
    if h : t.val < A.Tsteps then A.sched ⟨t.val, h⟩
    else B.sched ⟨t.val - A.Tsteps, by omega⟩
  sched_mem := fun t => by split_ifs with h; exact A.sched_mem _; exact B.sched_mem _
  Msg := fun t =>
    if h : t.val < A.Tsteps then A.Msg ⟨t.val, h⟩
    else B.Msg ⟨t.val - A.Tsteps, by omega⟩
  msgFintype := fun t => by split_ifs <;> infer_instance
  msgDecEq := fun t => by split_ifs <;> infer_instance
  bitBudget := fun t =>
    if h : t.val < A.Tsteps then A.bitBudget ⟨t.val, h⟩
    else B.bitBudget ⟨t.val - A.Tsteps, by omega⟩
  card_le_pow := fun t => by split_ifs with h; exact A.card_le_pow _; exact B.card_le_pow _
  enc := fun t xv recv =>
    if h : t.val < A.Tsteps then
      let tA : Fin A.Tsteps := ⟨t.val, h⟩
      have hmsg : (if h' : t.val < A.Tsteps then A.Msg ⟨t.val, h'⟩ else B.Msg ⟨t.val - A.Tsteps, by omega⟩) =
          A.Msg tA := dif_pos h
      hmsg ▸ A.enc tA (fun j => xv ⟨j.val, Nat.lt_add_right _ j.isLt⟩) (fun s =>
        let s' : Fin (A.Tsteps + B.Tsteps) := ⟨s.1.val, Nat.lt_add_right _ s.1.isLt⟩
        have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
            else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = A.Msg s.1 := dif_pos s.1.isLt
        hmsg_s ▸ recv ⟨s', s.2.1, by simp only [s', s.1.isLt, h, ↓reduceDIte]; exact s.2.2⟩)
    else
      let tB : Fin B.Tsteps := ⟨t.val - A.Tsteps, by omega⟩
      have hmsg : (if h' : t.val < A.Tsteps then A.Msg ⟨t.val, h'⟩ else B.Msg ⟨t.val - A.Tsteps, by omega⟩) =
          B.Msg tB := dif_neg h
      hmsg ▸ B.enc tB (fun j => xv ⟨L1 + j.val, Nat.add_lt_add_left j.isLt _⟩) (fun s =>
        let s' : Fin (A.Tsteps + B.Tsteps) := ⟨A.Tsteps + s.1.val, Nat.add_lt_add_left s.1.isLt _⟩
        have hs_nlt : ¬ (s'.val < A.Tsteps) := by simp [s']
        have hs_lt : s'.val < t.val := by
          have := s.2.1; dsimp only [s', tB] at *; omega
        have hs_sub : s'.val - A.Tsteps = s.1.val := by simp [s']
        have hs_dst : (if h' : s'.val < A.Tsteps then A.sched ⟨s'.val, h'⟩
            else B.sched ⟨s'.val - A.Tsteps, by omega⟩).2 =
            (if h' : t.val < A.Tsteps then A.sched ⟨t.val, h'⟩
            else B.sched ⟨t.val - A.Tsteps, by omega⟩).1 := by
          simp only [hs_nlt, h, ↓reduceDIte]
          have : (⟨s'.val - A.Tsteps, by omega⟩ : Fin B.Tsteps) = s.1 := Fin.ext hs_sub
          rw [this]; exact s.2.2
        have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
            else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = B.Msg s.1 := by
          rw [dif_neg hs_nlt]
          have : (⟨s'.val - A.Tsteps, by omega⟩ : Fin B.Tsteps) = s.1 := Fin.ext hs_sub
          rw [this]
        hmsg_s ▸ recv ⟨s', hs_lt, hs_dst⟩)
  dec := fun v xv recv j =>
    if hj : j.val < L1 then
      A.dec v (fun i => xv ⟨i.val, by omega⟩) (fun s =>
        let s' : Fin (A.Tsteps + B.Tsteps) := ⟨s.1.val, by omega⟩
        have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
            else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = A.Msg s.1 := dif_pos s.1.isLt
        hmsg_s ▸ recv ⟨s', by simp only [s', s.1.isLt, ↓reduceDIte]; exact s.2⟩) ⟨j.val, hj⟩
    else
      B.dec v (fun i => xv ⟨L1 + i.val, by omega⟩) (fun s =>
        let s' : Fin (A.Tsteps + B.Tsteps) := ⟨A.Tsteps + s.1.val, by omega⟩
        have hs_nlt : ¬ (s'.val < A.Tsteps) := by simp [s']
        have hs_sub : s'.val - A.Tsteps = s.1.val := by simp [s']
        have hs_dst : (if h' : s'.val < A.Tsteps then A.sched ⟨s'.val, h'⟩
            else B.sched ⟨s'.val - A.Tsteps, by omega⟩).2 = v := by
          simp only [hs_nlt, ↓reduceDIte]
          have : (⟨s'.val - A.Tsteps, by omega⟩ : Fin B.Tsteps) = s.1 := Fin.ext hs_sub
          rw [this]; exact s.2
        have hmsg_s : (if h' : s'.val < A.Tsteps then A.Msg ⟨s'.val, h'⟩
            else B.Msg ⟨s'.val - A.Tsteps, by omega⟩) = B.Msg s.1 := by
          rw [dif_neg hs_nlt]
          have : (⟨s'.val - A.Tsteps, by omega⟩ : Fin B.Tsteps) = s.1 := Fin.ext hs_sub
          rw [this]
        hmsg_s ▸ recv ⟨s', hs_dst⟩) ⟨j.val - L1, by omega⟩

/-- Pad a zero-error `S`-fiber algorithm from `Lpad ≥ L` down to `L` instances (padding extra
    coordinates with `1 : G`). -/
def padDown {L Lpad : ℕ} (hle : L ≤ Lpad) (A : ZeroErrTorusAlgo m G Lpad Lpad) :
    ZeroErrTorusAlgo m G L L where
  Tsteps := A.Tsteps
  sched := A.sched
  sched_mem := A.sched_mem
  Msg := A.Msg
  bitBudget := A.bitBudget
  card_le_pow := A.card_le_pow
  enc := fun t xv recv =>
    A.enc t (fun j => if h : j.val < L then xv ⟨j.val, h⟩ else 1) recv
  dec := fun v xv recv j =>
    A.dec v (fun i => if h : i.val < L then xv ⟨i.val, h⟩ else 1) recv ⟨j.val, by omega⟩

lemma padDown_output {S : Finset (Fin d)} {L Lpad : ℕ} (hle : L ≤ Lpad)
    (A : ZeroErrTorusAlgo m G Lpad Lpad)
    (hcorr : ∀ x v, A.output x v = fiberProd m S x v)
    (x : TorusVertex m → (Fin L → G)) (v : TorusVertex m) :
    (padDown hle A).output x v = fiberProd m S x v := by
  let xpad : TorusVertex m → (Fin Lpad → G) :=
    fun w j => if h : j.val < L then x w ⟨j.val, h⟩ else 1
  have hrun : ∀ t, (padDown hle A).runMsg x t = A.runMsg xpad t := by
    intro t
    suffices ∀ k (t : Fin A.Tsteps), t.val = k → (padDown hle A).runMsg x t = A.runMsg xpad t from
      this t.val t rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht
      rw [runMsg_eq (padDown hle A) x t, runMsg_eq A xpad t]
      change A.enc t (xpad (A.sched t).1) (fun s => (padDown hle A).runMsg x s.1) =
        A.enc t (xpad (A.sched t).1) (fun s => A.runMsg xpad s.1)
      congr 1; funext s; exact ih s.1.val (ht ▸ s.2.1) s.1 rfl
  funext j
  have h1 : (padDown hle A).output x v j = A.output xpad v ⟨j.val, by omega⟩ := by
    unfold output
    change A.dec v (xpad v) (fun s => (padDown hle A).runMsg x s.1) ⟨j.val, by omega⟩ =
      A.dec v (xpad v) (fun s => A.runMsg xpad s.1) ⟨j.val, by omega⟩
    congr 1; funext s; exact hrun s.1
  rw [h1, hcorr xpad v]
  unfold fiberProd
  refine Finset.prod_congr rfl fun u _ => ?_
  simp [xpad, j.isLt]

lemma padDown_linkBits {L Lpad : ℕ} (hle : L ≤ Lpad) (A : ZeroErrTorusAlgo m G Lpad Lpad)
    (l : TorusVertex m × TorusVertex m) :
    (padDown hle A).linkBits l = A.linkBits l := rfl

lemma parComp2_linkBits {S : Finset (Fin d)} {L1 L2 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L1) (B : ZeroErrTorusAlgo m G L2 L2)
    (l : TorusVertex m × TorusVertex m) :
    (parComp2 (S := S) A B).linkBits l = A.linkBits l + B.linkBits l := by
  unfold linkBits parComp2
  dsimp only
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => by simp [t.isLt]
  · refine Finset.sum_congr rfl fun t _ => by
      have hnot : ¬ (A.Tsteps + t.val < A.Tsteps) := by omega
      simp [hnot]

private lemma parComp2_sched_lt {S : Finset (Fin d)} {L1 L2 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L1) (B : ZeroErrTorusAlgo m G L2 L2)
    (tA : Fin A.Tsteps) :
    (parComp2 (S := S) A B).sched ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.sched tA := by
  dsimp only [parComp2]; rw [dif_pos tA.isLt]

private lemma parComp2_sched_ge {S : Finset (Fin d)} {L1 L2 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L1) (B : ZeroErrTorusAlgo m G L2 L2)
    (tB : Fin B.Tsteps) :
    (parComp2 (S := S) A B).sched ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ = B.sched tB := by
  dsimp only [parComp2]
  have hnot : ¬ (A.Tsteps + tB.val < A.Tsteps) := by omega
  rw [dif_neg hnot]
  congr 1; exact Fin.ext (by dsimp only; omega)

lemma parComp2_output {S : Finset (Fin d)} {L1 L2 : ℕ}
    (A : ZeroErrTorusAlgo m G L1 L1) (B : ZeroErrTorusAlgo m G L2 L2)
    (hA : ∀ x v, A.output x v = fiberProd m S x v)
    (hB : ∀ x v, B.output x v = fiberProd m S x v)
    (x : TorusVertex m → (Fin (L1 + L2) → G)) (v : TorusVertex m) :
    (parComp2 (S := S) A B).output x v = fiberProd m S x v := by
  let x1 : TorusVertex m → (Fin L1 → G) := fun w j => x w ⟨j.val, by omega⟩
  let x2 : TorusVertex m → (Fin L2 → G) := fun w j => x w ⟨L1 + j.val, by omega⟩
  have hcast_eq : ∀ {α β : Type} (h1 h2 : α = β) (a : β), h1 ▸ (h2.symm ▸ a) = a := by
    intro α β h1 h2 a; cases h1; rfl
  have hrunA : ∀ (tA : Fin A.Tsteps)
      (heq : (parComp2 (S := S) A B).Msg ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.Msg tA),
      heq ▸ (parComp2 (S := S) A B).runMsg x ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.runMsg x1 tA := by
    intro tA heq
    suffices ∀ k (tA : Fin A.Tsteps), tA.val = k →
        ∀ (heq : (parComp2 (S := S) A B).Msg ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.Msg tA),
          heq ▸ (parComp2 (S := S) A B).runMsg x ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩ = A.runMsg x1 tA from
      this tA.val tA rfl heq
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro tA hk heq
      rw [runMsg_eq (parComp2 (S := S) A B) x ⟨tA.val, Nat.lt_add_right B.Tsteps tA.isLt⟩, runMsg_eq A x1 tA]
      generalize hrm : (parComp2 (S := S) A B).runMsg x = rm
      dsimp only [parComp2]
      simp only [tA.isLt, ↓reduceDIte]
      refine (hcast_eq heq (dif_pos tA.isLt) _).trans ?_
      rw [← hrm]
      congr 1; funext s; exact ih s.1.val (hk ▸ s.2.1) s.1 rfl _
  have hrunB : ∀ (tB : Fin B.Tsteps)
      (heq : (parComp2 (S := S) A B).Msg ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ = B.Msg tB),
      heq ▸ (parComp2 (S := S) A B).runMsg x ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ = B.runMsg x2 tB := by
    intro tB heq
    suffices ∀ k (tB : Fin B.Tsteps), tB.val = k →
        ∀ (heq : (parComp2 (S := S) A B).Msg ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ = B.Msg tB),
          heq ▸ (parComp2 (S := S) A B).runMsg x ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩ = B.runMsg x2 tB from
      this tB.val tB rfl heq
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro tB hk heq
      rw [runMsg_eq (parComp2 (S := S) A B) x ⟨A.Tsteps + tB.val, Nat.add_lt_add_left tB.isLt A.Tsteps⟩,
        runMsg_eq B x2 tB]
      generalize hrm : (parComp2 (S := S) A B).runMsg x = rm
      have hnot : ¬ (A.Tsteps + tB.val < A.Tsteps) := by omega
      let tB' : Fin B.Tsteps := ⟨A.Tsteps + tB.val - A.Tsteps, by have := tB.isLt; omega⟩
      have hsub : tB' = tB := Fin.ext (by dsimp only [tB']; omega)
      dsimp only [parComp2]
      simp only [hnot, ↓reduceDIte]
      have hcast_B : ∀ {α : Type} (t1 : Fin B.Tsteps) (ht : t1 = tB)
          (heq1 : α = B.Msg tB) (heq2 : α = B.Msg t1) (a : B.Msg t1),
          heq1 ▸ (heq2.symm ▸ a) = ht ▸ a := by
        rintro _ _ rfl heq1 heq2 a; cases heq1; rfl
      refine (hcast_B tB' hsub heq (dif_neg hnot) _).trans ?_
      rw [← hrm]
      have hbody : ∀ (t1 : Fin B.Tsteps) (ht : t1 = tB)
          (xv' : Fin L2 → G) (hxv : xv' = x2 (B.sched t1).1)
          (recv' : (s : { s : Fin B.Tsteps // s.val < t1.val ∧ (B.sched s).2 = (B.sched t1).1 }) → B.Msg s.1)
          (hrecv : recv' = fun (s : { s : Fin B.Tsteps // s.val < t1.val ∧ (B.sched s).2 = (B.sched t1).1 }) => B.runMsg x2 s.1),
          ht ▸ B.enc t1 xv' recv' = B.enc tB (x2 (B.sched tB).1) (fun s => B.runMsg x2 s.1) := by
        rintro _ rfl _ rfl _ rfl; rfl
      refine hbody tB' hsub _ rfl _ ?_
      funext s; exact ih s.1.val (by
        have h1 := s.2.1
        have h2 : tB'.val = tB.val := congrArg Fin.val hsub
        omega) s.1 rfl _
  funext j
  unfold output
  generalize hrm : (parComp2 (S := S) A B).runMsg x = rm
  dsimp only [parComp2]
  rw [← hrm]
  split_ifs with hj
  · trans A.output x1 v ⟨j.val, hj⟩
    · unfold output; congr 1; funext s; exact hrunA s.1 _
    · rw [hA x1 v]; rfl
  · trans B.output x2 v ⟨j.val - L1, by omega⟩
    · unfold output; congr 1; funext s; exact hrunB s.1 _
    · rw [hB x2 v]
      unfold fiberProd
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [x2]
      congr 1; exact Fin.ext (by dsimp only; omega)

/-- Parallel composition of a `Fin K`-indexed family of zero-error `S`-fiber algorithms. -/
theorem parCompFin_exists {S : Finset (Fin d)} {K : ℕ}
    (L : Fin K → ℕ)
    (alg : ∀ k : Fin K, ZeroErrTorusAlgo m G (L k) (L k))
    (hcorr : ∀ k x v, (alg k).output x v = fiberProd m S x v) :
    ∃ A : ZeroErrTorusAlgo m G (∑ k : Fin K, L k) (∑ k : Fin K, L k),
      (∀ x v, A.output x v = fiberProd m S x v) ∧
      (∀ l, A.linkBits l = ∑ k : Fin K, (alg k).linkBits l) := by
  induction K with
  | zero =>
    refine ⟨castLen (by simp) (idAlgo 0), ?_, ?_⟩
    · intro x v; funext j; exact absurd j.isLt (by simp)
    · intro l; rw [castLen_linkBits, idAlgo_linkBits]; simp
  | succ n ih =>
    obtain ⟨Aprev, hprev_corr, hprev_bits⟩ :=
      ih (fun k : Fin n => L k.castSucc) (fun k => alg k.castSucc) (fun k => hcorr k.castSucc)
    have hsum : (∑ k : Fin n, L k.castSucc) + L (Fin.last n) = ∑ k : Fin (n + 1), L k :=
      (Fin.sum_univ_castSucc L).symm
    let A0 := parComp2 (S := S) Aprev (alg (Fin.last n))
    refine ⟨castLen hsum A0,
      castLen_output hsum A0 (parComp2_output Aprev (alg (Fin.last n)) hprev_corr (hcorr (Fin.last n))),
      fun l => ?_⟩
    rw [castLen_linkBits, parComp2_linkBits, hprev_bits l, Fin.sum_univ_castSucc]

end ZeroErrTorusAlgo

/-- Uniform directional torus link budget assigning `fp r` on `L_r^+` and `fm r` on `L_r^-`. -/
def uniformTorusBudget {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (fp fm : Fin d → ℝ) (l : TorusVertex m × TorusVertex m) : ℝ :=
  ∑ r : Fin d, ((if l.2 = torusStep r true l.1 then fp r else 0) +
                (if l.2 = torusStep r false l.1 then fm r else 0))

lemma uniformTorusBudget_nonneg {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    {fp fm : Fin d → ℝ} (hfp : ∀ r, 0 ≤ fp r) (hfm : ∀ r, 0 ≤ fm r)
    (l : TorusVertex m × TorusVertex m) : 0 ≤ uniformTorusBudget m fp fm l := by
  unfold uniformTorusBudget
  refine Finset.sum_nonneg fun r _ => add_nonneg ?_ ?_
  · split_ifs; exact hfp r; exact le_rfl
  · split_ifs; exact hfm r; exact le_rfl

lemma uniformTorusBudget_apply {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (fp fm : Fin d → ℝ) (r : Fin d) (b : Bool) (v : TorusVertex m) :
    uniformTorusBudget m fp fm (v, torusStep r b v) = if b then fp r else fm r := by
  unfold uniformTorusBudget
  rw [Finset.sum_eq_single r]
  · cases b
    · simp [ZeroErrTorusAlgo.torusStep_ne_dir_ach hm r v]
    · simp [(ZeroErrTorusAlgo.torusStep_ne_dir_ach hm r v).symm]
  · intro r' _ hr'
    have hne1 : torusStep r b v ≠ torusStep r' true v := fun h => by
      have hv := congrFun h r'
      simp only [torusStep, Function.update_self, Function.update_of_ne hr', ↓reduceIte] at hv
      have h1 : (1 : ZMod (m r')) = 0 := by linear_combination -hv
      have h1v : (1 : ZMod (m r')).val = 1 := by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := hm r'; omega)]
      rw [h1, ZMod.val_zero] at h1v; omega
    have hne2 : torusStep r b v ≠ torusStep r' false v := fun h => by
      have hv := congrFun h r'
      simp only [torusStep, Function.update_self, Function.update_of_ne hr',
        Bool.false_eq_true, ↓reduceIte] at hv
      have h1 : (1 : ZMod (m r')) = 0 := by linear_combination hv
      have h1v : (1 : ZMod (m r')).val = 1 := by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := hm r'; omega)]
      rw [h1, ZMod.val_zero] at h1v; omega
    simp [hne1, hne2]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma uniformTorusBudget_eval_plus {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (fp fm : Fin d → ℝ) (r : Fin d) (v : TorusVertex m) :
    uniformTorusBudget m fp fm (v, torusStep r true v) = fp r :=
  uniformTorusBudget_apply hm fp fm r true v

lemma uniformTorusBudget_eval_minus {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (fp fm : Fin d → ℝ) (r : Fin d) (v : TorusVertex m) :
    uniformTorusBudget m fp fm (v, torusStep r false v) = fm r :=
  uniformTorusBudget_apply hm fp fm r false v

/-- Product probability weight over direction vectors `dir : Fin d → Bool` with marginals `α r`. -/
def dirProdWeight {d : ℕ} (α : Fin d → ℝ) (dir : Fin d → Bool) : ℝ :=
  ∏ r : Fin d, if dir r then α r else 1 - α r

lemma dirProdWeight_nonneg {d : ℕ} {α : Fin d → ℝ} (hα : ∀ r, 0 ≤ α r ∧ α r ≤ 1)
    (dir : Fin d → Bool) : 0 ≤ dirProdWeight α dir :=
  Finset.prod_nonneg fun r _ => by split_ifs <;> linarith [hα r]

lemma sum_dirProdWeight {d : ℕ} (α : Fin d → ℝ) :
    ∑ dir : Fin d → Bool, dirProdWeight α dir = 1 := by
  unfold dirProdWeight
  rw [← Fintype.prod_sum (fun r (b : Bool) => if b then α r else 1 - α r)]
  refine Finset.prod_eq_one fun r _ => ?_
  simp

lemma sum_dirProdWeight_marginal {d : ℕ} (α : Fin d → ℝ) (r0 : Fin d) (b0 : Bool) :
    ∑ dir : Fin d → Bool, (if dir r0 = b0 then dirProdWeight α dir else 0) =
      if b0 then α r0 else 1 - α r0 := by
  -- Factor out coordinate `r0` from `Fintype.prod_sum`
  have h1 : ∀ dir : Fin d → Bool,
      (if dir r0 = b0 then dirProdWeight α dir else 0) =
        ∏ r : Fin d, if r = r0 then (if dir r = b0 then (if b0 then α r else 1 - α r) else 0)
          else (if dir r then α r else 1 - α r) := by
    intro dir
    by_cases h : dir r0 = b0
    · rw [if_pos h]
      unfold dirProdWeight
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hrr : r = r0
      · subst hrr; simp [h]
      · simp [hrr]
    · rw [if_neg h]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [h])
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun r (b : Bool) =>
    if r = r0 then (if b = b0 then (if b0 then α r else 1 - α r) else 0)
    else (if b then α r else 1 - α r))]
  rw [Finset.prod_eq_single r0]
  · cases b0 <;> simp
  · intro r _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ r0) h

set_option maxHeartbeats 800000 in
/-- **All-Reduce Operational Achievability (Theorems 2 & 3 + Appendix A):**
    For any nonempty `S ⊆ Fin d`, finite abelian group `G` (`|G| ≥ 2`), rate `R ≥ 0`,
    vector `u ∈ R • convexHull ℝ (Set.range (greedyVertex (gSubtorus m S)))`, and nonnegative
    directional budgets `fp, fm : Fin d → ℝ` satisfying `2 * u r ≤ fp r + fm r` for all `r`,
    the uniform directional link budget `uniformTorusBudget m fp fm` is operationally feasible
    for `S`-fiber All-Reduce at rate `R` with zero error (`ε_n = 0`). -/
theorem torus_allreduce_achievable {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (S : Finset (Fin d))
    {G : Type*} [CommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {R : ℝ} (hR : 0 ≤ R)
    {u : Fin d → ℝ} (hu : ∃ v ∈ convexHull ℝ (Set.range (greedyVertex (gSubtorus m S))), u = R • v)
    {fp fm : Fin d → ℝ} (hfp : ∀ r, 0 ≤ fp r) (hfm : ∀ r, 0 ≤ fm r)
    (hsum_le : ∀ r, 2 * u r ≤ fp r + fm r) :
    TorusAllReduceFeasible m S G R (uniformTorusBudget m fp fm) := by
  classical
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r => by have := hm r; omega
  have hlogG_pos : 0 < log2 (Fintype.card G : ℝ) := by
    unfold log2
    have h2 : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hG
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  -- Extract finite convex combination of greedy vertices `u = R • ∑ i ∈ t, w i • u*(g_S, σ i)`
  obtain ⟨v0, hv0, rfl⟩ := hu
  rw [convexHull_eq] at hv0
  rcases hv0 with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
  choose σ hσ using fun i (hi : i ∈ t) => hz i hi
  -- Define directional split fractions `α r ∈ [0, 1]` via eq. (11): `u_r^+ = min(2 R v_r, fp r)`
  let v_vec : Fin d → ℝ := t.centerMass w z
  have hv_nn : ∀ r, 0 ≤ v_vec r := by
    intro r
    simp only [v_vec]
    rw [t.centerMass_eq_of_sum_1 z hw1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [← hσ i hi]
    exact mul_nonneg (hw0 i hi)
      ((greedyVertex_mem_contraPolymatroid (gSubtorus_isSupermodularRank hm_ge1 S) (σ i hi)).1 r)
  let up : Fin d → ℝ := fun r => min (2 * (R * v_vec r)) (fp r)
  let um : Fin d → ℝ := fun r => 2 * (R * v_vec r) - up r
  have hup_le : ∀ r, up r ≤ fp r := fun r => min_le_right _ _
  have hum_le : ∀ r, um r ≤ fm r := by
    intro r
    have h1 := hsum_le r
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rcases le_total (2 * (R * v_vec r)) (fp r) with hle | hle
    · simp only [um, up, min_eq_left hle, sub_self]; exact hfm r
    · simp only [um, up, min_eq_right hle]; linarith
  let α : Fin d → ℝ := fun r => if R * v_vec r = 0 then 0 else up r / (2 * (R * v_vec r))
  have hα_bnd : ∀ r, 0 ≤ α r ∧ α r ≤ 1 := by
    intro r; simp only [α]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < 2 * (R * v_vec r) :=
        mul_pos two_pos (lt_of_le_of_ne (mul_nonneg hR (hv_nn r)) (Ne.symm h0))
      refine ⟨div_nonneg (le_min hpos.le (hfp r)) hpos.le, ?_⟩
      rw [div_le_one hpos]; exact min_le_left _ _
  have hα_up : ∀ r, α r * (2 * (R * v_vec r)) = up r := by
    intro r; simp only [α]
    split_ifs with h0
    · simp only [h0, mul_zero, zero_mul, up]
      exact (min_eq_left (hfp r)).symm
    · have hne : 2 * (R * v_vec r) ≠ 0 := mul_ne_zero two_ne_zero h0
      exact div_mul_cancel₀ _ hne
  have hα_um : ∀ r, (1 - α r) * (2 * (R * v_vec r)) = um r := by
    intro r; simp only [um]; linarith [hα_up r]
  -- Enumerate pairs `(i ∈ t, dir : Fin d → Bool)` as `Fin M`
  let PairType := { i : ι // i ∈ t } × (Fin d → Bool)
  let eP : PairType ≃ Fin (Fintype.card PairType) := Fintype.equivFin PairType
  set M := Fintype.card PairType
  let MS : ℕ := ZeroErrTorusAlgo.subtorusCard m S
  have hMS_pos : 0 < MS := by
    unfold MS ZeroErrTorusAlgo.subtorusCard
    exact Finset.prod_pos fun r _ => by have := hm r; omega
  -- Constant overhead `C_const` independent of `T_n`!
  let C_const : ℝ := (M : ℝ) * (2 * (∑ r : Fin d, (m r : ℝ)) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1))
  have hC_nn : 0 ≤ C_const := by
    unfold C_const
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg two_pos.le
      (Finset.sum_nonneg fun r _ => Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogG_pos.le) zero_le_one))
  -- Witness `T_n = n + 1`, `ε_n = 0`, `η_n = C_const / (n + 1)`
  refine ⟨fun n => n + 1, fun _ => 0, fun n => C_const / ((n + 1 : ℕ) : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  · exact tendsto_const_nhds
  · intro _; exact ⟨le_rfl, zero_le_one⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  · intro n; exact div_nonneg hC_nn (Nat.cast_nonneg _)
  · intro n
    set Tn : ℕ := n + 1
    have hTn_pos : (0 : ℝ) < (Tn : ℝ) := by exact_mod_cast Nat.succ_pos n
    set Ln : ℕ := Nat.floor ((Tn : ℝ) * R / log2 (Fintype.card G : ℝ))
    have hLn_le : (Ln : ℝ) * log2 (Fintype.card G : ℝ) ≤ (Tn : ℝ) * R := by
      have h1 := Nat.floor_le (div_nonneg (mul_nonneg hTn_pos.le hR) hlogG_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hlogG_pos.le
      have hne : log2 (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hlogG_pos
      have hsimp : (Tn : ℝ) * R / log2 (Fintype.card G : ℝ) * log2 (Fintype.card G : ℝ) =
          (Tn : ℝ) * R := by field_simp
      linarith
    -- Assign block count `c_p = ⌈w(i) * dirProdWeight α dir * Ln / MS⌉` to each pair `p = (i, dir)`
    let cOf : Fin M → ℕ := fun k =>
      let p := eP.symm k
      Nat.ceil (w p.1.1 * dirProdWeight α p.2 * (Ln : ℝ) / (MS : ℝ))
    have hc_le : ∀ k : Fin M,
        (cOf k : ℝ) ≤ w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2 * (Ln : ℝ) / (MS : ℝ) + 1 := by
      intro k
      exact le_of_lt (Nat.ceil_lt_add_one (div_nonneg
        (mul_nonneg (mul_nonneg (hw0 _ (eP.symm k).1.2) (dirProdWeight_nonneg hα_bnd _))
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    -- Sum of `MS * cOf k` is `≥ Ln`
    have hsum_len : Ln ≤ ∑ k : Fin M, MS * cOf k := by
      have hreal : (Ln : ℝ) ≤ ((∑ k : Fin M, MS * cOf k : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        have hsum_w : ∑ k : Fin M, w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2 = 1 := by
          rw [Equiv.sum_comp eP.symm (fun p : PairType => w p.1.1 * dirProdWeight α p.2)]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, sum_dirProdWeight, mul_one]
          rw [Finset.sum_coe_sort t w]; exact hw1
        calc (Ln : ℝ) = (∑ k : Fin M, w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2) * (Ln : ℝ) := by
              rw [hsum_w, one_mul]
          _ = ∑ k : Fin M, (MS : ℝ) * (w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2 * (Ln : ℝ) / (MS : ℝ)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hne : (MS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hMS_pos)
              field_simp
          _ ≤ ∑ k : Fin M, ((MS * cOf k : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [Nat.cast_mul]
              exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
      exact_mod_cast hreal
    -- Build `hierRing_exists` for each `k : Fin M` and combine via `parCompFin_exists` + `padDown`!
    choose alg halg_corr halg_bits using fun k : Fin M =>
      ZeroErrTorusAlgo.hierRing_exists (m := m) (G := G) hm hG
        (σ (eP.symm k).1.1 (eP.symm k).1.2) (eP.symm k).2 S (cOf k)
    obtain ⟨Aall, hAall_corr, hAall_bits⟩ :=
      ZeroErrTorusAlgo.parCompFin_exists (S := S) (fun k => MS * cOf k) alg halg_corr
    let Apad := ZeroErrTorusAlgo.padDown hsum_len Aall
    let P := Apad.toFiberProtocol (S := S)
    refine ⟨P, fun v => ?_, fun l hl => ?_⟩
    · rw [ZeroErrTorusAlgo.toFiberProtocol_errProb_zero Apad
        (ZeroErrTorusAlgo.padDown_output hsum_len Aall hAall_corr)]
    · -- Check link budget on `l ∈ torusLinks m`
      rw [ZeroErrTorusAlgo.toFiberProtocol_linkBits, ZeroErrTorusAlgo.padDown_linkBits, hAall_bits]
      unfold torusLinks torusLinksSub at hl
      rcases Finset.mem_biUnion.mp hl with ⟨r, _, hr⟩
      -- Either `l = (v, torusStep r true v)` or `l = (v, torusStep r false v)`
      have hcase : ∀ (b : Bool) (v : TorusVertex m), l = (v, torusStep r b v) →
          ∑ k : Fin M, (alg k).linkBits l ≤ (Tn : ℝ) * (uniformTorusBudget m fp fm l + C_const / (Tn : ℝ)) := by
        intro b v hl_eq
        subst hl_eq
        rw [uniformTorusBudget_apply hm fp fm r b v]
        by_cases hrS : r ∈ S
        · -- Bound each term `k : Fin M`
          have hterm_le : ∀ k : Fin M,
              (if r ∈ S ∧ b = (eP.symm k).2 r then
                2 * ((m r : ℝ) - 1) *
                  (groupVecBits G (ZeroErrTorusAlgo.subtorusCard m (S \ permPrefixIn S (σ (eP.symm k).1.1 (eP.symm k).1.2) r) * cOf k) : ℝ)
              else 0) ≤
              (if b = (eP.symm k).2 r then
                w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2 *
                  (2 * greedyVertex (gSubtorus m S) (σ (eP.symm k).1.1 (eP.symm k).1.2) r) * ((Tn : ℝ) * R) +
                2 * (m r : ℝ) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1)
              else 0) := by
            intro k
            simp only [hrS, true_and]
            split_ifs with hb
            · set p := eP.symm k
              set σk := σ p.1.1 p.1.2
              set Mrem := ZeroErrTorusAlgo.subtorusCard m (S \ permPrefixIn S σk r)
              have hMrem_le : (Mrem : ℝ) ≤ (MS : ℝ) := by
                have hsub : S \ permPrefixIn S σk r ⊆ S := Finset.sdiff_subset
                have : Mrem ∣ MS := Finset.prod_dvd_prod_of_subset _ _ m hsub
                exact_mod_cast Nat.le_of_dvd hMS_pos this
              have hMrem_eq : (Mrem : ℝ) / (MS : ℝ) = 1 / axisProd m (permPrefixIn S σk r) := by
                have hsub : permPrefixIn S σk r ⊆ S := Finset.filter_subset _ S
                have hsplit : axisProd m S =
                    axisProd m (S \ permPrefixIn S σk r) * axisProd m (permPrefixIn S σk r) := by
                  unfold axisProd; exact (Finset.prod_sdiff hsub).symm
                have hne1 : axisProd m S ≠ 0 := ne_of_gt (axisProd_pos hm_ge1 S)
                have hne2 : axisProd m (permPrefixIn S σk r) ≠ 0 :=
                  ne_of_gt (axisProd_pos hm_ge1 _)
                have hne3 : axisProd m (S \ permPrefixIn S σk r) ≠ 0 :=
                  ne_of_gt (axisProd_pos hm_ge1 _)
                rw [ZeroErrTorusAlgo.subtorusCard_cast, ZeroErrTorusAlgo.subtorusCard_cast, hsplit]
                field_simp
              have hgv : greedyVertex (gSubtorus m S) σk r =
                  ((m r : ℝ) - 1) / axisProd m (permPrefixIn S σk r) := by
                rw [greedyVertex_gSubtorus hm_ge1 S σk r, if_pos hrS]
              have hbits := groupVecBits_le G hG (Mrem * cOf k)
              have hck := hc_le k
              have hmr1_nn : 0 ≤ (m r : ℝ) - 1 := by
                have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
                linarith
              have hmr_le : (m r : ℝ) - 1 ≤ (m r : ℝ) := by linarith
              calc 2 * ((m r : ℝ) - 1) * (groupVecBits G (Mrem * cOf k) : ℝ)
                  ≤ 2 * ((m r : ℝ) - 1) * (((Mrem * cOf k : ℕ) : ℝ) * log2 (Fintype.card G : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_left hbits (by linarith)
                _ = 2 * ((m r : ℝ) - 1) * (Mrem : ℝ) * (cOf k : ℝ) * log2 (Fintype.card G : ℝ) +
                    2 * ((m r : ℝ) - 1) := by rw [Nat.cast_mul]; ring
                _ ≤ 2 * ((m r : ℝ) - 1) * (Mrem : ℝ) *
                      (w p.1.1 * dirProdWeight α p.2 * (Ln : ℝ) / (MS : ℝ) + 1) * log2 (Fintype.card G : ℝ) +
                    2 * (m r : ℝ) := by
                      have hnn : 0 ≤ 2 * ((m r : ℝ) - 1) * (Mrem : ℝ) * log2 (Fintype.card G : ℝ) := by
                        positivity
                      nlinarith
                _ = w p.1.1 * dirProdWeight α p.2 *
                      (2 * (((m r : ℝ) - 1) * ((Mrem : ℝ) / (MS : ℝ)))) *
                      ((Ln : ℝ) * log2 (Fintype.card G : ℝ)) +
                    2 * ((m r : ℝ) - 1) * (Mrem : ℝ) * log2 (Fintype.card G : ℝ) + 2 * (m r : ℝ) := by ring
                _ ≤ w p.1.1 * dirProdWeight α p.2 *
                      (2 * greedyVertex (gSubtorus m S) σk r) * ((Tn : ℝ) * R) +
                    2 * (m r : ℝ) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1) := by
                      rw [hMrem_eq, hgv]
                      have h1 : (((m r : ℝ) - 1) * (1 / axisProd m (permPrefixIn S σk r))) =
                          ((m r : ℝ) - 1) / axisProd m (permPrefixIn S σk r) := by ring
                      rw [h1]
                      have hcoeff_nn : 0 ≤ w p.1.1 * dirProdWeight α p.2 *
                          (2 * (((m r : ℝ) - 1) / axisProd m (permPrefixIn S σk r))) :=
                        mul_nonneg (mul_nonneg (hw0 _ p.1.2) (dirProdWeight_nonneg hα_bnd _))
                          (mul_nonneg two_pos.le (div_nonneg hmr1_nn (axisProd_pos hm_ge1 _).le))
                      have hmain := mul_le_mul_of_nonneg_left hLn_le hcoeff_nn
                      have hrem : 2 * ((m r : ℝ) - 1) * (Mrem : ℝ) * log2 (Fintype.card G : ℝ) ≤
                          2 * (m r : ℝ) * (MS : ℝ) * log2 (Fintype.card G : ℝ) := by
                        have hmul1 : ((m r : ℝ) - 1) * (Mrem : ℝ) ≤ (m r : ℝ) * (MS : ℝ) :=
                          mul_le_mul hmr_le hMrem_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                        nlinarith
                      linarith
            · exact le_rfl
          -- Sum `hterm_le` over `k : Fin M`
          have hsum_main : ∑ k : Fin M,
              (if b = (eP.symm k).2 r then
                w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2 *
                  (2 * greedyVertex (gSubtorus m S) (σ (eP.symm k).1.1 (eP.symm k).1.2) r) * ((Tn : ℝ) * R)
              else 0) = (Tn : ℝ) * (if b then up r else um r) := by
            rw [Equiv.sum_comp eP.symm (fun p : PairType =>
              if b = p.2 r then
                w p.1.1 * dirProdWeight α p.2 *
                  (2 * greedyVertex (gSubtorus m S) (σ p.1.1 p.1.2) r) * ((Tn : ℝ) * R)
              else 0)]
            rw [Fintype.sum_prod_type]
            have hinner : ∀ i : { i : ι // i ∈ t },
                (∑ dir : Fin d → Bool,
                  if b = dir r then
                    w i.1 * dirProdWeight α dir *
                      (2 * greedyVertex (gSubtorus m S) (σ i.1 i.2) r) * ((Tn : ℝ) * R)
                  else 0) =
                (if b then α r else 1 - α r) *
                  (w i.1 * (2 * greedyVertex (gSubtorus m S) (σ i.1 i.2) r) * ((Tn : ℝ) * R)) := by
              intro i
              have hrew : ∀ dir : Fin d → Bool,
                  (if b = dir r then
                    w i.1 * dirProdWeight α dir *
                      (2 * greedyVertex (gSubtorus m S) (σ i.1 i.2) r) * ((Tn : ℝ) * R)
                  else 0) =
                  (if dir r = b then dirProdWeight α dir else 0) *
                    (w i.1 * (2 * greedyVertex (gSubtorus m S) (σ i.1 i.2) r) * ((Tn : ℝ) * R)) := by
                intro dir
                by_cases h : dir r = b
                · simp [h]; ring
                · have h' : b ≠ dir r := Ne.symm h
                  simp [h, h']
              simp_rw [hrew, ← Finset.sum_mul, sum_dirProdWeight_marginal]
            simp_rw [hinner, ← Finset.mul_sum]
            have hsum_v : ∑ i : { i : ι // i ∈ t },
                w i.1 * (2 * greedyVertex (gSubtorus m S) (σ i.1 i.2) r) * ((Tn : ℝ) * R) =
                (Tn : ℝ) * (2 * (R * v_vec r)) := by
              have hv_eq : v_vec r = ∑ i : { i : ι // i ∈ t },
                  w i.1 * greedyVertex (gSubtorus m S) (σ i.1 i.2) r := by
                simp only [v_vec, t.centerMass_eq_of_sum_1 z hw1, Finset.sum_apply, Pi.smul_apply,
                  smul_eq_mul]
                rw [← Finset.sum_attach t (fun i => w i * z i r)]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hσ i.1 i.2]
              rw [hv_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsum_v]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hα_um r]; ring
            · simp only [↓reduceIte]; rw [← hα_up r]; ring
          have hsum_rem : ∑ k : Fin M,
              (if b = (eP.symm k).2 r then
                2 * (m r : ℝ) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1)
              else 0) ≤ C_const := by
            have hmr_le_sum : (m r : ℝ) ≤ ∑ r' : Fin d, (m r' : ℝ) :=
              Finset.single_le_sum (fun r' _ => Nat.cast_nonneg _) (Finset.mem_univ r)
            calc ∑ k : Fin M, (if b = (eP.symm k).2 r then
                    2 * (m r : ℝ) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1) else 0)
                ≤ ∑ _k : Fin M, 2 * (∑ r' : Fin d, (m r' : ℝ)) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  have hnn : 0 ≤ (MS : ℝ) * log2 (Fintype.card G : ℝ) + 1 := by positivity
                  split_ifs
                  · nlinarith
                  · positivity
              _ = C_const := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsplit_sum : ∑ k : Fin M,
              (if b = (eP.symm k).2 r then
                w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2 *
                  (2 * greedyVertex (gSubtorus m S) (σ (eP.symm k).1.1 (eP.symm k).1.2) r) * ((Tn : ℝ) * R) +
                2 * (m r : ℝ) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1)
              else 0) =
              (∑ k : Fin M, if b = (eP.symm k).2 r then
                w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2 *
                  (2 * greedyVertex (gSubtorus m S) (σ (eP.symm k).1.1 (eP.symm k).1.2) r) * ((Tn : ℝ) * R)
              else 0) +
              (∑ k : Fin M, if b = (eP.symm k).2 r then
                2 * (m r : ℝ) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          have hle_total : ∑ k : Fin M, (alg k).linkBits (v, torusStep r b v) ≤
              (Tn : ℝ) * (if b then up r else um r) + C_const := by
            have h1 : ∑ k : Fin M, (alg k).linkBits (v, torusStep r b v) ≤
                ∑ k : Fin M, (if b = (eP.symm k).2 r then
                  w (eP.symm k).1.1 * dirProdWeight α (eP.symm k).2 *
                    (2 * greedyVertex (gSubtorus m S) (σ (eP.symm k).1.1 (eP.symm k).1.2) r) * ((Tn : ℝ) * R) +
                  2 * (m r : ℝ) * ((MS : ℝ) * log2 (Fintype.card G : ℝ) + 1)
                else 0) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [halg_bits k r b v]
              exact hterm_le k
            exact le_trans h1 (by rw [hsplit_sum, hsum_main]; exact add_le_add_right hsum_rem _)
          have hbud : (Tn : ℝ) * (if b then up r else um r) + C_const ≤
              (Tn : ℝ) * ((if b then fp r else fm r) + C_const / (Tn : ℝ)) := by
            have hne : (Tn : ℝ) ≠ 0 := ne_of_gt hTn_pos
            have hrhs : (Tn : ℝ) * ((if b then fp r else fm r) + C_const / (Tn : ℝ)) =
                (Tn : ℝ) * (if b then fp r else fm r) + C_const := by field_simp
            rw [hrhs]
            refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hTn_pos.le) C_const
            cases b
            · exact hum_le r
            · exact hup_le r
          exact le_trans hle_total hbud
        · -- `r ∉ S`: link bits are `0 ≤ Tn * (fp/fm + C/Tn)`
          simp_rw [halg_bits]
          simp only [hrS, false_and, ↓reduceIte, Finset.sum_const_zero]
          refine mul_nonneg hTn_pos.le (add_nonneg ?_ (div_nonneg hC_nn hTn_pos.le))
          cases b
          · exact hfm r
          · exact hfp r
      rcases Finset.mem_union.mp hr with hp | hm'
      · rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
        exact hcase true v rfl
      · rcases Finset.mem_image.mp hm' with ⟨v, _, rfl⟩
        exact hcase false v rfl

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

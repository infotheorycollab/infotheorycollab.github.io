import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.ProfileGeometry

/-!
# Covert Broadcast Square-Root Region — Operational Channel Model (Definition 2)

Length-`n` deterministic and stochastic broadcast codes, error probabilities, warden
induced output distribution, empirical active-mass vector `b_n`, conditional output
divergences `F_j`, covert capacity-key regions `Cdet(k)` and `Cstoch(k)`, and
single-user capacities `Ldet(k)` and `Lstoch(k)`.
-/

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section OperationalDefinitions

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- A length-`n` stochastic broadcast code for `(W_1, W_2, W_Z)` (Definition 2). -/
structure StochBCCode (X Y1 Y2 : Type*) [Fintype X] [Fintype Y1] [Fintype Y2] (n : ℕ) where
  M1 : ℕ
  M2 : ℕ
  KS : ℕ
  hM1 : 0 < M1
  hM2 : 0 < M2
  hKS : 0 < KS
  keyDist : ProbDist (Fin KS)
  enc : DMC (Fin M1 × Fin M2 × Fin KS) (Fin n → X)
  dec1 : (Fin n → Y1) × Fin KS → Fin M1
  dec2 : (Fin n → Y2) × Fin KS → Fin M2

/-- A length-`n` deterministic broadcast code (Definition 2). -/
structure DetBCCode (X Y1 Y2 : Type*) [Fintype X] [Fintype Y1] [Fintype Y2] (n : ℕ) where
  M1 : ℕ
  M2 : ℕ
  KS : ℕ
  hM1 : 0 < M1
  hM2 : 0 < M2
  hKS : 0 < KS
  keyDist : ProbDist (Fin KS)
  encFun : Fin M1 × Fin M2 × Fin KS → (Fin n → X)
  dec1 : (Fin n → Y1) × Fin KS → Fin M1
  dec2 : (Fin n → Y2) × Fin KS → Fin M2

/-- Convert a deterministic encoder function into a degenerate stochastic encoder kernel. -/
def detEncKernel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) : DMC α β where
  trans a b := if b = f a then 1 else 0
  nonneg a b := by split_ifs <;> norm_num
  sum_one a := by simp

/-- Embed a deterministic broadcast code as a stochastic broadcast code. -/
def DetBCCode.toStoch {n : ℕ} (c : DetBCCode X Y1 Y2 n) : StochBCCode X Y1 Y2 n where
  M1 := c.M1
  M2 := c.M2
  KS := c.KS
  hM1 := c.hM1
  hM2 := c.hM2
  hKS := c.hKS
  keyDist := c.keyDist
  enc := detEncKernel c.encFun
  dec1 := c.dec1
  dec2 := c.dec2

/-- Joint distribution of `(M_1, M_2, S_n)` with independent uniform messages and key `keyDist`. -/
noncomputable def StochBCCode.msgKeyDist {n : ℕ} (c : StochBCCode X Y1 Y2 n) :
    ProbDist (Fin c.M1 × Fin c.M2 × Fin c.KS) :=
  haveI : Nonempty (Fin c.M1) := ⟨⟨0, c.hM1⟩⟩
  haveI : Nonempty (Fin c.M2) := ⟨⟨0, c.hM2⟩⟩
  ProbDist.uniform.prod (ProbDist.uniform.prod c.keyDist)

/-- Joint distribution of `(T, X^n)` where `T = (M_2, S_n)`. -/
noncomputable def StochBCCode.txDist {n : ℕ} (c : StochBCCode X Y1 Y2 n) :
    ProbDist ((Fin c.M2 × Fin c.KS) × (Fin n → X)) :=
  (c.enc.joint c.msgKeyDist).map fun p => ((p.1.2.1, p.1.2.2), p.2)

/-- Marginal distribution of `T = (M_2, S_n)`. -/
noncomputable def StochBCCode.tDist {n : ℕ} (c : StochBCCode X Y1 Y2 n) :
    ProbDist (Fin c.M2 × Fin c.KS) :=
  haveI : Nonempty (Fin c.M2) := ⟨⟨0, c.hM2⟩⟩
  ProbDist.uniform.prod c.keyDist

/-- Marginal channel input law `P_{X^n}`. -/
noncomputable def StochBCCode.inputDist {n : ℕ} (c : StochBCCode X Y1 Y2 n) :
    ProbDist (Fin n → X) :=
  outDist c.enc c.msgKeyDist

/-- Induced output distribution `P_{Y^n}` across a DMC `W : DMC X Y`. -/
noncomputable def StochBCCode.outputDist {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W : DMC X Y) :
    ProbDist (Fin n → Y) :=
  outDist (W.power n) c.inputDist

/-- Conditional input law `P_{X^n | M_2 = m2, S_n = s}` averaged uniformly over `M_1`. -/
noncomputable def StochBCCode.condInputGivenT {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (t : Fin c.M2 × Fin c.KS) : ProbDist (Fin n → X) where
  pmf x := ((1 : ℝ) / (c.M1 : ℝ)) * ∑ m1 : Fin c.M1, c.enc.trans (m1, t.1, t.2) x
  nonneg x := mul_nonneg (by positivity) (Finset.sum_nonneg fun m1 _ => c.enc.nonneg _ _)
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [c.enc.sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hM1 : (c.M1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.hM1.ne'
    field_simp [hM1]

/-- Conditional output law `P_{Y^n | T = t}` across `W^{⊗ n}`. -/
noncomputable def StochBCCode.condOutGivenT {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W : DMC X Y)
    (t : Fin c.M2 × Fin c.KS) : ProbDist (Fin n → Y) :=
  outDist (W.power n) (c.condInputGivenT t)

/-- Conditional output divergence against silence `F_W := E_T[D(P_{Y^n | T} ‖ W_0^{⊗ n})]` (eq. (11)). -/
noncomputable def StochBCCode.condDivF {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W : DMC X Y) (x0 : X) : ℝ :=
  ∑ t : Fin c.M2 × Fin c.KS,
    c.tDist.pmf t * klNats (c.condOutGivenT W t) (Bridge.iidDist (dmcRow W x0) n)

/-- Receiver 1 average error probability `Pr[M̂_1 ≠ M_1]`. -/
noncomputable def StochBCCode.err1 {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W1 : DMC X Y1) : ℝ :=
  ∑ m1 : Fin c.M1, ∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
    c.msgKeyDist.pmf (m1, m2, s) *
      ∑ y : Fin n → Y1,
        if c.dec1 (y, s) ≠ m1 then (dmcComp c.enc (W1.power n)).trans (m1, m2, s) y else 0

/-- Receiver 2 average error probability `Pr[M̂_2 ≠ M_2]`. -/
noncomputable def StochBCCode.err2 {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W2 : DMC X Y2) : ℝ :=
  ∑ m1 : Fin c.M1, ∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
    c.msgKeyDist.pmf (m1, m2, s) *
      ∑ y : Fin n → Y2,
        if c.dec2 (y, s) ≠ m2 then (dmcComp c.enc (W2.power n)).trans (m1, m2, s) y else 0

/-- Sum of marginal error probabilities `err1 + err2` (equivalent to joint error `P_{e,n} → 0`
    since `max(err1, err2) ≤ P_{e,n} ≤ err1 + err2`). -/
noncomputable def StochBCCode.errProb {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W1 : DMC X Y1) (W2 : DMC X Y2) : ℝ :=
  c.err1 W1 + c.err2 W2

lemma StochBCCode.err1_nonneg {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W1 : DMC X Y1) :
    0 ≤ c.err1 W1 := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (c.msgKeyDist.nonneg _) (Finset.sum_nonneg fun _ _ => ?_)
  split_ifs
  · exact (dmcComp c.enc (W1.power n)).nonneg _ _
  · exact le_rfl

lemma StochBCCode.err2_nonneg {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W2 : DMC X Y2) :
    0 ≤ c.err2 W2 := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (c.msgKeyDist.nonneg _) (Finset.sum_nonneg fun _ _ => ?_)
  split_ifs
  · exact (dmcComp c.enc (W2.power n)).nonneg _ _
  · exact le_rfl

lemma StochBCCode.errProb_nonneg {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (W1 : DMC X Y1) (W2 : DMC X Y2) : 0 ≤ c.errProb W1 W2 :=
  add_nonneg (c.err1_nonneg W1) (c.err2_nonneg W2)

/-- Normalized empirical active-symbol vector `b_{n,x} := (1 / s) ∑_{i=1}^n Pr[X_i = x]` (eq. (10)). -/
noncomputable def StochBCCode.empActiveVec {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (x0 : X) (s : ℝ) : Active X x0 → ℝ :=
  fun x => (1 / s) * ∑ i : Fin n, (c.inputDist.map fun w => w i).pmf x.1

/-- Achievability of a rate pair `(L_1, L_2)` under stochastic encoding at key rate `k` (Definition 2). -/
def AchievableStoch (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (δ k L1 L2 : ℝ) : Prop :=
  0 ≤ L1 ∧ 0 ≤ L2 ∧
  ∃ codes : ∀ n : ℕ, StochBCCode X Y1 Y2 (n + 1),
    (k = 0 → ∀ n, (codes n).KS = 1) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      entNats (codes n).keyDist ≤ (k + ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
    Tendsto (fun n => (codes n).errProb W1 W2) atTop (𝓝 0) ∧
    (∀ n, klNats ((codes n).outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (L1 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ Real.log ((codes n).M1 : ℝ)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (L2 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ Real.log ((codes n).M2 : ℝ))

/-- Achievability of a rate pair `(L_1, L_2)` under deterministic encoding at key rate `k` (Definition 2). -/
def AchievableDet (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (δ k L1 L2 : ℝ) : Prop :=
  0 ≤ L1 ∧ 0 ≤ L2 ∧
  ∃ codes : ∀ n : ℕ, DetBCCode X Y1 Y2 (n + 1),
    (k = 0 → ∀ n, (codes n).KS = 1) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      entNats (codes n).keyDist ≤ (k + ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
    Tendsto (fun n => (codes n).toStoch.errProb W1 W2) atTop (𝓝 0) ∧
    (∀ n, klNats ((codes n).toStoch.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (L1 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ Real.log ((codes n).M1 : ℝ)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (L2 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ Real.log ((codes n).M2 : ℝ))

/-- Stochastic covert broadcast capacity-key region `𝒞_stoch(k)` (Definition 2). -/
def Cstoch (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (δ k : ℝ) : Set (ℝ × ℝ) :=
  closure { p : ℝ × ℝ | AchievableStoch W1 W2 WZ x0 δ k p.1 p.2 }

/-- Deterministic covert broadcast capacity-key region `𝒞_det(k)` (Definition 2). -/
def Cdet (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (δ k : ℝ) : Set (ℝ × ℝ) :=
  closure { p : ℝ × ℝ | AchievableDet W1 W2 WZ x0 δ k p.1 p.2 }

/-- Single-user stochastic covert capacity `L_stoch^*(k)` (Definition 2: `|ℳ_{1,n}| = 1`, `Y := Y_2`). -/
noncomputable def Lstoch (WY : DMC X Y) (WZ : DMC X Z) (x0 : X) (δ k : ℝ) : ℝ :=
  sSup { L : ℝ | (0, L) ∈ Cstoch WY WY WZ x0 δ k }

/-- Single-user deterministic covert capacity `L_det^*(k)` (Definition 2: `|ℳ_{1,n}| = 1`, `Y := Y_2`). -/
noncomputable def Ldet (WY : DMC X Y) (WZ : DMC X Z) (x0 : X) (δ k : ℝ) : ℝ :=
  sSup { L : ℝ | 0 ≤ L ∧ (0, L) ∈ closure { p : ℝ × ℝ |
    p.1 = 0 ∧ 0 ≤ p.2 ∧
    ∃ codes : ∀ n : ℕ, DetBCCode X Y Y (n + 1),
      (∀ n, (codes n).M1 = 1) ∧
      (k = 0 → ∀ n, (codes n).KS = 1) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        entNats (codes n).keyDist ≤ (k + ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
      Tendsto (fun n => (codes n).toStoch.errProb WY WY) atTop (𝓝 0) ∧
      (∀ n, klNats ((codes n).toStoch.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (p.2 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ Real.log ((codes n).M2 : ℝ)) } }

lemma Cdet_subset_Cstoch (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (δ k : ℝ) :
    Cdet W1 W2 WZ x0 δ k ⊆ Cstoch W1 W2 WZ x0 δ k := by
  apply closure_mono
  rintro ⟨L1, L2⟩ ⟨hL1, hL2, codes, hk0, hkey, herr, hkl, hm1, hm2⟩
  exact ⟨hL1, hL2, fun n => (codes n).toStoch, hk0, hkey, herr, hkl, hm1, hm2⟩

/-- Silent code achieves `(0, 0)` for any `δ > 0, k ≥ 0`. -/
lemma zero_mem_Cdet (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) :
    (0, 0) ∈ Cdet W1 W2 WZ x0 δ k := by
  apply subset_closure
  refine ⟨le_rfl, le_rfl, ?_⟩
  let code : ∀ n : ℕ, DetBCCode X Y1 Y2 (n + 1) := fun n =>
    { M1 := 1, M2 := 1, KS := 1, hM1 := by omega, hM2 := by omega, hKS := by omega,
      keyDist := pointMass 0,
      encFun := fun _ _ => x0,
      dec1 := fun _ => 0,
      dec2 := fun _ => 0 }
  refine ⟨code, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    filter_upwards with n
    have hent : entNats (code n).keyDist = 0 := by
      rw [entNats_eq_sum]
      simp [code, pointMass]
    rw [hent]
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · have herr : ∀ n, (code n).toStoch.errProb W1 W2 = 0 := by
      intro n
      have h1 : (code n).toStoch.err1 W1 = 0 := by
        refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun s _ => ?_
        have hinner : (∑ y : Fin (n + 1) → Y1,
            if (code n).toStoch.dec1 (y, s) ≠ m1 then
              (dmcComp (code n).toStoch.enc (W1.power (n + 1))).trans (m1, m2, s) y else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have heq : (code n).toStoch.dec1 (y, s) = m1 :=
            Fin.ext (by have := m1.2; dsimp [code, DetBCCode.toStoch] at this ⊢; omega)
          simp [heq]
        rw [hinner, mul_zero]
      have h2 : (code n).toStoch.err2 W2 = 0 := by
        refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun s _ => ?_
        have hinner : (∑ y : Fin (n + 1) → Y2,
            if (code n).toStoch.dec2 (y, s) ≠ m2 then
              (dmcComp (code n).toStoch.enc (W2.power (n + 1))).trans (m1, m2, s) y else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have heq : (code n).toStoch.dec2 (y, s) = m2 :=
            Fin.ext (by have := m2.2; dsimp [code, DetBCCode.toStoch] at this ⊢; omega)
          simp [heq]
        rw [hinner, mul_zero]
      unfold StochBCCode.errProb; linarith
    simp_rw [herr]
    exact tendsto_const_nhds
  · intro n
    have hin : (code n).toStoch.inputDist = pointMass (fun _ => x0) := by
      apply probDist_ext; intro w
      change (∑ a : Fin 1 × Fin 1 × Fin 1, (code n).toStoch.msgKeyDist.pmf a *
        (if w = fun _ => x0 then (1 : ℝ) else 0)) = if w = fun _ => x0 then 1 else 0
      split_ifs with hw
      · simp_rw [mul_one]
        exact (code n).toStoch.msgKeyDist.sum_one
      · simp
    have hout : (code n).toStoch.outputDist WZ = Bridge.iidDist (dmcRow WZ x0) (n + 1) := by
      rw [StochBCCode.outputDist, hin, outDist_pointMass]
      apply probDist_ext; intro z
      rfl
    rw [hout, klNats_self]
    exact hδ.le
  · intro ε hε
    filter_upwards with n
    simp only [code, Nat.cast_one, Real.log_one]
    have hs : 0 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := Real.sqrt_nonneg _
    nlinarith
  · intro ε hε
    filter_upwards with n
    simp only [code, Nat.cast_one, Real.log_one]
    have hs : 0 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := Real.sqrt_nonneg _
    nlinarith

/-- Downward closure of `Cdet(k)` on `ℝ_{≥ 0}^2`. -/
lemma Cdet_downwardClosed (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (δ k : ℝ)
    {p q : ℝ × ℝ} (hp : p ∈ Cdet W1 W2 WZ x0 δ k) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2)
    (h1 : q.1 ≤ p.1) (h2 : q.2 ≤ p.2) :
    q ∈ Cdet W1 W2 WZ x0 δ k := by
  rw [Cdet, Metric.mem_closure_iff] at hp ⊢
  intro ε hε
  obtain ⟨r, hr, hdist⟩ := hp ε hε
  rcases hr with ⟨hr1, hr2, codes, hk0, hkey, herr, hkl, hm1, hm2⟩
  refine ⟨(min q.1 r.1, min q.2 r.2), ?_, ?_⟩
  · refine ⟨le_min hq1 hr1, le_min hq2 hr2, codes, hk0, hkey, herr, hkl, ?_, ?_⟩
    · intro η hη
      filter_upwards [hm1 η hη] with n hn
      have hmin : min q.1 r.1 ≤ r.1 := min_le_right _ _
      have hs : 0 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := Real.sqrt_nonneg _
      nlinarith
    · intro η hη
      filter_upwards [hm2 η hη] with n hn
      have hmin : min q.2 r.2 ≤ r.2 := min_le_right _ _
      have hs : 0 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := Real.sqrt_nonneg _
      nlinarith
  · rw [Prod.dist_eq] at hdist ⊢
    have d1 : dist q.1 (min q.1 r.1) ≤ dist p.1 r.1 := by
      simp only [Real.dist_eq]
      rcases le_total q.1 r.1 with hqr | hrq
      · rw [min_eq_left hqr, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right hrq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have d2 : dist q.2 (min q.2 r.2) ≤ dist p.2 r.2 := by
      simp only [Real.dist_eq]
      rcases le_total q.2 r.2 with hqr | hrq
      · rw [min_eq_left hqr, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right hrq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    exact (max_le_max d1 d2).trans_lt hdist

end OperationalDefinitions

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

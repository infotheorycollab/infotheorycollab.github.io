import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.OperationalModel

/-! ## Equivalence of the stochastic one-message model and the zero-first-rate slice -/

open InfoTheory InfoTheory.Bridge Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]

/-- Replace the first message by a private, independent uniform sample at the encoder. -/
noncomputable abbrev StochBCCode.oneMessage {n : ℕ} (c : StochBCCode X Y Y n) :
    StochBCCode X Y Y n where
  M1 := 1
  M2 := c.M2
  KS := c.KS
  hM1 := one_pos
  hM2 := c.hM2
  hKS := c.hKS
  keyDist := c.keyDist
  enc :=
    { trans := fun m x => (c.condInputGivenT m.2).pmf x
      nonneg := fun m => (c.condInputGivenT m.2).nonneg
      sum_one := fun m => (c.condInputGivenT m.2).sum_one }
  dec1 := fun _ => 0
  dec2 := c.dec2

private lemma average_first_message {n : ℕ} (c : StochBCCode X Y Y n)
    (f : Fin c.M1 → Fin c.M2 → Fin c.KS → ℝ) :
    (∑ m2, ∑ s, c.tDist.pmf (m2, s) * ((1 / (c.M1 : ℝ)) * ∑ m1, f m1 m2 s)) =
      ∑ m1, ∑ m2, ∑ s, c.msgKeyDist.pmf (m1, m2, s) * f m1 m2 s := by
  calc
    _ = ∑ m2, ∑ s, ∑ m1, c.msgKeyDist.pmf (m1, m2, s) * f m1 m2 s := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun m1 _ => ?_
      simp [StochBCCode.tDist, StochBCCode.msgKeyDist, ProbDist.prod, ProbDist.uniform]
      ring
    _ = ∑ m2, ∑ m1, ∑ s, c.msgKeyDist.pmf (m1, m2, s) * f m1 m2 s :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma oneMessage_msgKey {n : ℕ} (c : StochBCCode X Y Y n)
    (m1 : Fin 1) (m2 : Fin c.M2) (s : Fin c.KS) :
    c.oneMessage.msgKeyDist.pmf (m1, m2, s) = c.tDist.pmf (m2, s) := by
  simp only [StochBCCode.oneMessage, StochBCCode.msgKeyDist, StochBCCode.tDist, ProbDist.prod,
    ProbDist.uniform, Fintype.card_fin, Nat.cast_one, div_one, one_mul]

lemma StochBCCode.oneMessage_inputDist {n : ℕ} (c : StochBCCode X Y Y n) :
    c.oneMessage.inputDist = c.inputDist := by
  apply probDist_ext
  intro x
  simp only [StochBCCode.inputDist, outDist_pmf]
  simp_rw [Fintype.sum_prod_type]
  change (∑ m1 : Fin 1, ∑ m2, ∑ s, c.oneMessage.msgKeyDist.pmf (m1, m2, s) *
    (c.condInputGivenT (m2, s)).pmf x) = _
  rw [Fin.sum_univ_one]
  calc
    _ = ∑ m2, ∑ s, c.tDist.pmf (m2, s) * (c.condInputGivenT (m2, s)).pmf x := by
      refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
      rw [oneMessage_msgKey c 0 m2 s]
    _ = _ := average_first_message c (fun m1 m2 s => c.enc.trans (m1, m2, s) x)

private lemma oneMessage_trans {n : ℕ} (c : StochBCCode X Y Y n) (W : DMC X Y)
    (m1 : Fin 1) (m2 : Fin c.M2) (s : Fin c.KS) (y : Fin n → Y) :
    (dmcComp c.oneMessage.enc (W.power n)).trans (m1, m2, s) y =
      (1 / (c.M1 : ℝ)) * ∑ i : Fin c.M1, (dmcComp c.enc (W.power n)).trans (i, m2, s) y := by
  simp only [dmcComp_trans, StochBCCode.oneMessage, StochBCCode.condInputGivenT, mul_assoc,
    Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]

lemma StochBCCode.oneMessage_err2 {n : ℕ} (c : StochBCCode X Y Y n) (W : DMC X Y) :
    c.oneMessage.err2 W = c.err2 W := by
  classical
  unfold StochBCCode.err2
  change (∑ m1 : Fin 1, ∑ m2, ∑ s, c.oneMessage.msgKeyDist.pmf (m1, m2, s) *
    ∑ y, if c.dec2 (y, s) ≠ m2 then (dmcComp c.oneMessage.enc (W.power n)).trans (m1, m2, s) y
    else 0) = _
  rw [Fin.sum_univ_one]
  have hSum (m2 : Fin c.M2) (s : Fin c.KS) :
      (∑ y, if c.dec2 (y, s) ≠ m2 then
        (1 / (c.M1 : ℝ)) * ∑ m1, (dmcComp c.enc (W.power n)).trans (m1, m2, s) y else 0) =
      (1 / (c.M1 : ℝ)) * ∑ m1, ∑ y,
        if c.dec2 (y, s) ≠ m2 then (dmcComp c.enc (W.power n)).trans (m1, m2, s) y else 0 := by
    let v := fun (m1 : Fin c.M1) (y : Fin n → Y) =>
      if c.dec2 (y, s) ≠ m2 then (dmcComp c.enc (W.power n)).trans (m1, m2, s) y else 0
    calc
      _ = ∑ y, ∑ m1, (1 / (c.M1 : ℝ)) * v m1 y := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : c.dec2 (y, s) ≠ m2 <;> simp [v, h, Finset.mul_sum]
      _ = ∑ m1, ∑ y, (1 / (c.M1 : ℝ)) * v m1 y := Finset.sum_comm
      _ = _ := by simp only [v, Finset.mul_sum]
  calc
    _ = ∑ m2, ∑ s, c.tDist.pmf (m2, s) * ((1 / (c.M1 : ℝ)) * ∑ m1, ∑ y,
        if c.dec2 (y, s) ≠ m2 then (dmcComp c.enc (W.power n)).trans (m1, m2, s) y else 0) := by
      refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
      rw [oneMessage_msgKey c 0 m2 s]
      congr 1
      calc
        _ = ∑ y, if c.dec2 (y, s) ≠ m2 then
            (1 / (c.M1 : ℝ)) * ∑ m1, (dmcComp c.enc (W.power n)).trans (m1, m2, s) y else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs with h
          · exact oneMessage_trans c W 0 m2 s y
          · rfl
        _ = _ := hSum m2 s
    _ = _ := average_first_message c (fun m1 m2 s => ∑ y,
      if c.dec2 (y, s) ≠ m2 then (dmcComp c.enc (W.power n)).trans (m1, m2, s) y else 0)

lemma StochBCCode.oneMessage_errProb_le {n : ℕ} (c : StochBCCode X Y Y n) (W : DMC X Y) :
    c.oneMessage.errProb W W ≤ c.errProb W W := by
  classical
  have hz : c.oneMessage.err1 W = 0 := by
    simp only [StochBCCode.err1]
    apply Finset.sum_eq_zero
    intro m1 _
    have hm1 : m1 = (0 : Fin 1) := Subsingleton.elim _ _
    subst m1
    simp
  rw [StochBCCode.errProb, hz, zero_add, c.oneMessage_err2, StochBCCode.errProb]
  linarith [c.err1_nonneg W]

/-- Achievable second rates with the first message alphabet fixed to a singleton. -/
def AchievableStochOneMessage (W : DMC X Y) (WZ : DMC X Z) (x0 : X)
    (δ k L : ℝ) : Prop :=
  0 ≤ L ∧
  ∃ codes : ∀ n : ℕ, StochBCCode X Y Y (n + 1),
    (∀ n, (codes n).M1 = 1) ∧
    (k = 0 → ∀ n, (codes n).KS = 1) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      entNats (codes n).keyDist ≤ (k + ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
    Tendsto (fun n => (codes n).errProb W W) atTop (𝓝 0) ∧
    (∀ n, klNats ((codes n).outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (L - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ Real.log ((codes n).M2 : ℝ))

private lemma achievable_oneMessage_of_broadcast (W : DMC X Y) (WZ : DMC X Z)
    (x0 : X) (δ k L1 L2 : ℝ) (h : AchievableStoch W W WZ x0 δ k L1 L2) :
    AchievableStochOneMessage W WZ x0 δ k L2 := by
  obtain ⟨_, hL, codes, hk, hkey, hErr, hKL, _, hRate⟩ := h
  refine ⟨hL, fun n => (codes n).oneMessage, fun _ => rfl, hk, hkey, ?_, ?_, hRate⟩
  · exact squeeze_zero (fun n => ((codes n).oneMessage).errProb_nonneg W W)
      (fun n => (codes n).oneMessage_errProb_le W) hErr
  · intro n
    simpa only [StochBCCode.outputDist, StochBCCode.oneMessage_inputDist] using hKL n

private lemma achievable_broadcast_of_oneMessage (W : DMC X Y) (WZ : DMC X Z)
    (x0 : X) (δ k L : ℝ) (h : AchievableStochOneMessage W WZ x0 δ k L) :
    AchievableStoch W W WZ x0 δ k 0 L := by
  obtain ⟨hL, codes, hM1, hk, hkey, hErr, hKL, hRate⟩ := h
  refine ⟨le_rfl, hL, codes, hk, hkey, hErr, hKL, ?_, hRate⟩
  intro ε hε
  filter_upwards with n
  rw [hM1, Nat.cast_one, Real.log_one, zero_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (Real.sqrt_nonneg _)

/-- The same-channel broadcast slice gives precisely the single-user stochastic capacity
from codes whose first message alphabet is a singleton at every blocklength. -/
theorem Lstoch_eq_single_message_capacity (W : DMC X Y) (WZ : DMC X Z) (x0 : X) (δ k : ℝ) :
    Lstoch W WZ x0 δ k = sSup (closure {L | AchievableStochOneMessage W WZ x0 δ k L}) := by
  unfold Lstoch
  congr 1
  ext L
  constructor
  · intro h
    have hImage : L ∈ Prod.snd '' Cstoch W W WZ x0 δ k := ⟨(0, L), h, rfl⟩
    apply closure_mono _ (image_closure_subset_closure_image continuous_snd hImage)
    rintro l ⟨⟨l₁, l₂⟩, hAch, rfl⟩
    exact achievable_oneMessage_of_broadcast W WZ x0 δ k l₁ l₂ hAch
  · intro h
    change (0, L) ∈ closure {p : ℝ × ℝ | AchievableStoch W W WZ x0 δ k p.1 p.2}
    have hImage : (0, L) ∈ (fun l : ℝ => ((0 : ℝ), l)) ''
        closure {l | AchievableStochOneMessage W WZ x0 δ k l} := ⟨L, h, rfl⟩
    apply closure_mono _ (image_closure_subset_closure_image (continuous_const.prodMk continuous_id) hImage)
    rintro p ⟨l, hAch, rfl⟩
    exact achievable_broadcast_of_oneMessage W WZ x0 δ k l hAch

run_cmd do
  let result := ``Lstoch_eq_single_message_capacity
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

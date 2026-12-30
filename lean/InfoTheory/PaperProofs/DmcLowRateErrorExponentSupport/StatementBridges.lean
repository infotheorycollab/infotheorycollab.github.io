import Mathlib.Data.EReal.Inv
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.GvEquivalence
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.AcyclicRub

/-! Extended-real expurgation, continuity and attained-maximum clauses in the supporting-line and acyclic bounds. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Set
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
open scoped BigOperators

/-- The Hölder weight is continuous across the midpoint where its formula changes. -/
theorem gWeight_continuousOn {r : ℝ} (hr : 0 < r) :
    ContinuousOn (gWeight r) (Icc 0 1) := by
  let t : ℝ → ℝ := fun α => |1 - 2 * α|
  have ht : MapsTo t (Icc 0 1) (Icc 0 1) := by
    intro α hα
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩
  have hct : Continuous t := by
    unfold t
    fun_prop
  have hratio : ContinuousOn (fun α => (2 : ℝ) ^ r / phiG r (t α)) (Icc 0 1) :=
    continuousOn_const.div ((continuousOn_phiG hr).comp hct.continuousOn ht)
      (fun α hα => (phiG_pos hr (ht hα).1 (ht hα).2).ne')
  apply hratio.congr
  intro α hα
  change gWeight r α = (2 : ℝ) ^ r / phiG r (t α)
  rw [← gWeight_eval_t hr (ht hα).1 (ht hα).2]
  dsimp [t]
  by_cases h : 0 ≤ 1 - 2 * α
  · rw [abs_of_nonneg h, show (1 - (1 - 2 * α)) / 2 = α by ring]
  · rw [abs_of_neg (lt_of_not_ge h), show (1 - -(1 - 2 * α)) / 2 = 1 - α by ring,
      gWeight_symm]

/-- The endpoint formula for `Hv` is the attained maximum over the printed interval. -/
theorem Hv_isGreatest {z D B L v : ℝ} (hv : 0 < v) :
    let f := fun w : ℝ => (1 - (3 / 2) * w) * log2 D +
      w * (2 * bParam z + (1 / 2) * log2 B + log2 L)
    IsGreatest (f '' Icc 0 v) (Hv z D B L v) := by
  intro f
  refine ⟨?_, ?_⟩
  · have h : Hv z D B L v = max (f 0) (f v) := by simp [Hv, f]
    rw [h]
    rcases le_total (f 0) (f v) with h₁ | h₂
    · rw [max_eq_right h₁]
      exact ⟨v, ⟨hv.le, le_rfl⟩, rfl⟩
    · rw [max_eq_left h₂]
      exact ⟨0, ⟨le_rfl, hv.le⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact linear_le_Hv hw.1 hw.2 hv

/-- The low-rate combined bound depends only on the Bhattacharyya coefficient. -/
theorem LW_eq_of_le_critical {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) {R : ℝ} (hR : 0 ≤ R) (hcrit : R ≤ tWStar W) :
    LW W R = max (aParam (bhatt W) - R) (sSup (exSet (bhatt W) R)) := by
  rw [LW, thm3_Er_eq_az_sub_R W hW hR hcrit, expurgatedExponent_binary_eq]

private lemma exists_pos_of_sum_one {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∑ i, a i = 1) : ∃ i, 0 < a i := by
  by_contra! h
  have hn : ∑ i, a i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  linarith

private lemma gallagerZ_pos_input {β : Type*} [Fintype β] (W : DMC Bool β)
    (s : ℝ) (P : ProbDist Bool) : 0 < gallagerZ W s P := by
  classical
  obtain ⟨x, hx⟩ := exists_pos_of_sum_one P.pmf P.sum_one
  obtain ⟨y, hy⟩ := exists_pos_of_sum_one (W.trans x) (W.sum_one x)
  have hnonneg (y : β) : 0 ≤ ∑ i : Bool, P.pmf i * (W.trans i y) ^ (1 / s) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (Real.rpow_nonneg (W.nonneg i y) _))
  have hinner : 0 < ∑ i : Bool, P.pmf i * (W.trans i y) ^ (1 / s) :=
    (mul_pos hx (Real.rpow_pos_of_pos hy _)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (P.nonneg i) (Real.rpow_nonneg (W.nonneg i y) _))
        (Finset.mem_univ x))
  unfold gallagerZ
  exact (Real.rpow_pos_of_pos hinner s).trans_le
    (Finset.single_le_sum (fun y _ => Real.rpow_nonneg (hnonneg y) _) (Finset.mem_univ y))

/-- The Gallager input-law supremum is the maximum over the binary simplex. -/
theorem AW_attained {β : Type*} [Fintype β] (W : DMC Bool β) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ P : ProbDist Bool, AW W ρ = gallagerE0 W ρ P ∧
      ∀ Q : ProbDist Bool, gallagerE0 W ρ Q ≤ gallagerE0 W ρ P := by
  let s : ℝ := 1 + ρ
  let Z (q : ℝ) : ℝ := ∑ y : β,
    ((1 - q) * (W.trans false y) ^ (1 / s) + q * (W.trans true y) ^ (1 / s)) ^ s
  have hZc : Continuous Z := by
    unfold Z
    refine continuous_finsetSum _ fun y _ => ?_
    exact (Real.continuous_rpow_const (q := s) (by dsimp [s]; linarith)).comp'
      (((continuous_const.sub continuous_id').mul continuous_const).add
        (continuous_id'.mul continuous_const))
  have hZ (P : ProbDist Bool) : Z (P.pmf true) = gallagerZ W s P := by
    have hsum := P.sum_one
    rw [Fintype.sum_bool] at hsum
    have hf : P.pmf false = 1 - P.pmf true := by linarith
    simp [Z, gallagerZ, hf, add_comm]
  have hI : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn hI hZc.continuousOn
  let P := ProbDist.bernoulli q hq.1 hq.2
  have hqP : P.pmf true = q := rfl
  have hbound (Q : ProbDist Bool) : gallagerE0 W ρ Q ≤ gallagerE0 W ρ P := by
    have hsum := Q.sum_one
    rw [Fintype.sum_bool] at hsum
    have hQ : Q.pmf true ∈ Icc (0 : ℝ) 1 := ⟨Q.nonneg true, by linarith [Q.nonneg false]⟩
    have h : Z q ≤ Z (Q.pmf true) := isMinOn_iff.1 hmin _ hQ
    rw [← hqP, hZ P, hZ Q] at h
    exact neg_le_neg (log2_le_log2 (gallagerZ_pos_input W s P) h)
  refine ⟨P, ?_, hbound⟩
  unfold AW
  have hP : gallagerE0 W ρ P ∈ {v : ℝ | ∃ Q : ProbDist Bool, v = gallagerE0 W ρ Q} :=
    ⟨P, rfl⟩
  have hl : ∀ v ∈ {v : ℝ | ∃ Q : ProbDist Bool, v = gallagerE0 W ρ Q},
      v ≤ gallagerE0 W ρ P := by
    rintro _ ⟨Q, rfl⟩
    exact hbound Q
  exact le_antisymm (csSup_le ⟨_, hP⟩ hl) (le_csSup ⟨gallagerE0 W ρ P, hl⟩ hP)

/-! Proposition 1(1) with genuine extended suprema, including disjoint output supports
and negative rates. Coerce individual objective values before taking the supremum. -/

def extendedSup (S : Set ℝ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' S)

lemma extendedSup_finite {S : Set ℝ} (hne : S.Nonempty) (hb : BddAbove S) :
    extendedSup S = ↑(sSup S) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨v, hv, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hb hv)
  · by_contra! h
    obtain ⟨x, hx, hxs⟩ := EReal.exists_between_coe_real h
    apply (EReal.coe_lt_coe_iff.mp hxs).not_ge
    apply csSup_le hne
    intro v hv
    exact EReal.coe_le_coe_iff.mp (le_trans (le_sSup (show (v : EReal) ∈
      (fun t : ℝ => (t : EReal)) '' S from ⟨v, hv, rfl⟩)) hx.le)

lemma extendedSup_infinite {S : Set ℝ} (hb : ¬ BddAbove S) : extendedSup S = ⊤ := by
  apply (EReal.eq_top_iff_forall_lt _).mpr
  intro y
  by_contra! h
  apply hb
  refine ⟨y, fun v hv => EReal.coe_le_coe_iff.mp (le_trans ?_ h)⟩
  exact le_sSup (Set.mem_image_of_mem _ hv)

def exValues {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (R : ℝ) : Set ℝ :=
  { v | ∃ (ρ : ℝ) (P : ProbDist α), 1 ≤ ρ ∧
    v = -ρ * log2 (∑ i, ∑ j, P.pmf i * P.pmf j *
      (∑ y, Real.sqrt (W.trans i y * W.trans j y)) ^ (1 / ρ)) - ρ * R }

def extendedExponent {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (R : ℝ) :=
  extendedSup (exValues W R)

private lemma scaled_sup {A S : Set ℝ} {c : ℝ} (hc : 0 < c) (hne : A.Nonempty)
    (hsub : ∀ a ∈ A, c * a ∈ S) (hdom : ∀ v ∈ S, ∃ a ∈ A, v ≤ c * a) :
    extendedSup S = ↑c * extendedSup A := by
  by_cases hb : BddAbove A
  · have hle : ∀ v ∈ S, v ≤ c * sSup A := by
      intro v hv
      obtain ⟨a, ha, h⟩ := hdom v hv
      exact h.trans (mul_le_mul_of_nonneg_left (le_csSup hb ha) hc.le)
    have hs : BddAbove S := ⟨_, hle⟩
    obtain ⟨a, ha⟩ := hne
    have hsne : S.Nonempty := ⟨_, hsub a ha⟩
    rw [extendedSup_finite hsne hs, extendedSup_finite ⟨a, ha⟩ hb, ← EReal.coe_mul]
    exact congrArg (fun x : ℝ => (x : EReal)) (le_antisymm (csSup_le hsne hle)
      ((le_div_iff₀' hc).mp (csSup_le ⟨a, ha⟩ fun x hx =>
        (le_div_iff₀' hc).mpr (le_csSup hs (hsub x hx)))))
  · have hs : ¬ BddAbove S := by
      rintro ⟨m, hm⟩
      exact hb ⟨m / c, fun x hx => (le_div_iff₀' hc).mpr (hm (hsub x hx))⟩
    rw [extendedSup_infinite hs, extendedSup_infinite hb, EReal.coe_mul_top_of_pos hc]

variable {β : Type*} [Fintype β]

theorem extendedExponent_binary (W : DMC Bool β) (R : ℝ) :
    extendedExponent W R = extendedSup (exSet (bhatt W) R) := by
  refine (scaled_sup (A := exSet (bhatt W) R) (S := exValues W R) zero_lt_one
    ⟨_, 1, le_rfl, rfl⟩ ?_ ?_).trans (by rw [EReal.coe_one, one_mul])
  · rintro _ ⟨ρ, hρ, rfl⟩
    refine ⟨ρ, ProbDist.uniform, hρ, ?_⟩
    rw [objective_uniform, one_mul]
  · rintro _ ⟨ρ, P, hρ, rfl⟩
    refine ⟨_, ⟨ρ, hρ, rfl⟩, ?_⟩
    have := log2_le_log2' (half_pos' W ρ) (objective_ge W P (by linarith : 0 < ρ))
    nlinarith

theorem extendedExponent_power (W : DMC Bool β) (R : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    extendedExponent (W.power n) (n * R) = ↑(n : ℝ) * extendedSup (exSet (bhatt W) R) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpow (ρ : ℝ) : log2 (((1 + bhatt W ^ (1 / ρ)) / 2) ^ n) =
      (n : ℝ) * log2 ((1 + bhatt W ^ (1 / ρ)) / 2) := by
    unfold log2; rw [Real.log_pow]; ring
  apply scaled_sup (A := exSet (bhatt W) R) (S := exValues (W.power n) (n * R)) hn' ⟨_, 1, le_rfl, rfl⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    refine ⟨ρ, ProbDist.uniform, hρ, ?_⟩
    rw [power_objective_uniform, hlogpow]
    ring
  · rintro _ ⟨ρ, P, hρ, rfl⟩
    refine ⟨_, ⟨ρ, hρ, rfl⟩, ?_⟩
    have := log2_le_log2' (pow_pos (half_pos' W ρ) n)
      (power_objective_ge W n P (by linarith : 0 < ρ))
    rw [hlogpow] at this
    nlinarith

theorem prop1_extended (W : DMC Bool β) (R : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ↑(1 / (n : ℝ)) * extendedExponent (W.power n) (n * R) = extendedExponent W R ∧
    extendedExponent W R = extendedSup (exSet (bhatt W) R) := by
  refine ⟨?_, extendedExponent_binary W R⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [extendedExponent_power W R n hn, ← mul_assoc, ← EReal.coe_mul, one_div_mul_cancel hn'.ne',
    EReal.coe_one, one_mul, extendedExponent_binary]

private lemma ez_zero (R ρ : ℝ) (hρ : 0 < ρ) :
    -ρ * log2 ((1 + (0 : ℝ) ^ (1 / ρ)) / 2) - ρ * R = ρ * (1 - R) := by
  rw [Real.zero_rpow (by positivity : (1 / ρ : ℝ) ≠ 0), add_zero,
    log2_div one_ne_zero two_ne_zero, log2_one, log2_two]
  ring

/-- For positive overlap the weaker bound by minus log z suffices even at R = 0. -/
theorem exSet_bounded {z R : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : 0 ≤ R ∧ (0 < z ∨ 1 ≤ R)) : BddAbove (exSet z R) := by
  rcases hz.eq_or_lt with e | hp
  · subst z
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    rw [ez_zero R ρ (by linarith)]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by rcases h.2 with h|h <;> linarith)
  · refine ⟨-log2 z, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    have hρ' : 0 < ρ := by linarith
    have ht := Real.rpow_le_one hz hz1 (by positivity : (0 : ℝ) ≤ 1 / ρ)
    have hl := log2_le_log2 (Real.rpow_pos_of_pos hp (1 / ρ))
      (show z ^ (1 / ρ) ≤ (1 + z ^ (1 / ρ)) / 2 by linarith)
    rw [log2_rpow hp] at hl
    have heq : ρ * (1 / ρ * log2 z) = log2 z := by field_simp
    linarith [mul_le_mul_of_nonneg_left hl hρ'.le, mul_nonneg hρ'.le h.1]

theorem prop1_extended_finite (W : DMC Bool β) (R : ℝ)
    (h : 0 ≤ R ∧ (0 < bhatt W ∨ 1 ≤ R)) :
    extendedExponent W R = ↑(expurgatedExponent W R) := by
  rw [extendedExponent_binary, expurgatedExponent_binary_eq]
  exact extendedSup_finite ⟨_, 1, le_rfl, rfl⟩
    (exSet_bounded (bhatt_nonneg W) (bhatt_le_one W) h)

theorem exSet_unbounded (W : DMC Bool β) (R : ℝ)
    (h : R < 0 ∨ (bhatt W = 0 ∧ R < 1)) : ¬ BddAbove (exSet (bhatt W) R) := by
  rintro ⟨m, hm⟩
  have large (a : ℝ) (ha : 0 < a) : ∃ ρ : ℝ, 1 ≤ ρ ∧ m < ρ * a :=
    ⟨max 1 (m / a + 1), le_max_left _ _,
      (div_lt_iff₀ ha).mp ((lt_add_one _).trans_le (le_max_right _ _))⟩
  rcases h with h | ⟨e, h⟩
  · obtain ⟨ρ, hρ, hlt⟩ := large (-R) (by linarith)
    have hρ' : 0 < ρ := by linarith
    have ht := Real.rpow_le_one (bhatt_nonneg W) (bhatt_le_one W)
      (by positivity : (0 : ℝ) ≤ 1 / ρ)
    have hl := log2_le_log2 (half_pos' W ρ)
      (show (1 + bhatt W ^ (1 / ρ)) / 2 ≤ 1 by linarith)
    rw [log2_one] at hl
    have hu := hm (show _ ∈ exSet (bhatt W) R from ⟨ρ, hρ, rfl⟩)
    nlinarith
  · obtain ⟨ρ, hρ, hlt⟩ := large (1 - R) (by linarith)
    have hu := hm (show _ ∈ exSet (bhatt W) R from ⟨ρ, hρ, rfl⟩)
    rw [e, ez_zero R ρ (by linarith)] at hu
    exact hlt.not_ge hu

theorem prop1_extended_infinite (W : DMC Bool β) (R : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : R < 0 ∨ (bhatt W = 0 ∧ R < 1)) :
    extendedExponent (W.power n) (n * R) = ⊤ ∧ extendedExponent W R = ⊤ ∧
      extendedSup (exSet (bhatt W) R) = ⊤ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [extendedExponent_power W R n hn, extendedExponent_binary,
    extendedSup_infinite (exSet_unbounded W R h), EReal.coe_mul_top_of_pos hn']
  exact ⟨rfl, rfl, rfl⟩

/-- Both finite closed forms in the same extended codomain as the block identity. -/
theorem prop1_extended_eval (W : DMC Bool β) (hW : DistinctOverlapping W) (R : ℝ) :
    (0 < R → R ≤ sWParam (bhatt W) →
      extendedExponent W R = ↑(bParam (bhatt W) * dGV R)) ∧
    (sWParam (bhatt W) ≤ R →
      extendedExponent W R = ↑(aParam (bhatt W) - R)) := by
  constructor
  · intro hR hs
    rw [prop1_extended_finite W R ⟨hR.le, .inl hW.1⟩,
      (prop1_expurgated_eval W hW R).1 hR hs]
  · intro hs
    have hR := (thm3_sW_lt_Rcrit W hW).1.le.trans hs
    rw [prop1_extended_finite W R ⟨hR, .inl hW.1⟩, (prop1_expurgated_eval W hW R).2 hs]

run_cmd do
  for result in #[``gWeight_continuousOn, ``Hv_isGreatest, ``LW_eq_of_le_critical, ``AW_attained,
      ``prop1_extended, ``prop1_extended_finite, ``prop1_extended_infinite, ``prop1_extended_eval] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent

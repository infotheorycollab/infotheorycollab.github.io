import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.NoiselessCode

/-! The exact infinite-capacity branch with noiseless Bob and noisy Eve. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

open GaussianWiretapBlockCode

private def noiselessSpacing (P : ℝ) (n : ℕ) : ℝ := Real.sqrt P / ((n : ℝ) + 1)

private theorem noiselessSpacing_pos {P : ℝ} (hP : 0 < P) (n : ℕ) :
    0 < noiselessSpacing P n :=
  div_pos (Real.sqrt_pos.mpr hP) (by positivity)

private theorem noiselessSpacing_power {P : ℝ} (hP : 0 < P) (n : ℕ) :
    noiselessSpacing P (n + 1) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * P := by
  have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hle : noiselessSpacing P (n + 1) ≤ Real.sqrt P := (div_le_iff₀ (by positivity)).2
    (le_mul_of_one_le_right (Real.sqrt_nonneg P) hden)
  have hP' : P ≤ ((n + 1 : ℕ) : ℝ) * P :=
    le_mul_of_one_le_left hP.le (by exact_mod_cast Nat.succ_pos n)
  calc
    noiselessSpacing P (n + 1) ^ 2 ≤ (Real.sqrt P) ^ 2 := by
      nlinarith [noiselessSpacing_pos hP (n + 1)]
    _ = P := Real.sq_sqrt hP.le
    _ ≤ _ := hP'

/-- At zero Bob noise, every finite nonnegative rate has an actual
peak-power code sequence with zero error and vanishing absolute leakage. -/
theorem noiseless_rate_codes {P Q B R : ℝ} (hP : 0 < P) (hB : 0 < B) (_hR : 0 ≤ R) :
    ∃ c : ∀ n, GaussianWiretapBlockCode n P Q 0 B,
      (∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (((c n).extraMessages + 1 : ℕ) : ℝ)) ∧
      (∀ n, (c n).error = 0) ∧ Tendsto (fun n => (c n).leakage) atTop (𝓝 0) ∧
      Tendsto (fun n => (blockMutualInformation (c n).eveLaw).toReal) atTop (𝓝 0) ∧
      ∀ n ω, (∑ i, (c n).signal ω i ^ 2) ≤ (n : ℝ) * P := by
  let d := noiselessSpacing P
  let m (n : ℕ) := ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊
  let c : ∀ n, GaussianWiretapBlockCode n P Q 0 B
    | 0 => zeroRateCode 0 Q 0 B hP.le
    | n + 1 => noiselessRateCode n (m (n + 1)) Q B (noiselessSpacing_pos hP (n + 1)).le
        (noiselessSpacing_power hP n)
  have hz := zeroRateCode_exact 0 Q 0 B hP.le
  have hc (n : ℕ) := noiselessRateCode_exact n (m (n + 1)) Q hB
    (noiselessSpacing_pos hP (n + 1)) (noiselessSpacing_power hP n)
  have hsizes (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (((c n).extraMessages + 1 : ℕ) : ℝ) := by
    cases n with
    | zero => change (2 : ℝ) ^ ((0 : ℝ) * R) ≤ ((0 + 1 : ℕ) : ℝ); simp
    | succ n =>
      change (2 : ℝ) ^ ((n.succ : ℝ) * R) ≤ ((m n.succ + 1 : ℕ) : ℝ)
      exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (m n.succ))
  have herror (n : ℕ) : (c n).error = 0 := by
    cases n with
    | zero => exact hz.2.1
    | succ n => exact (hc n).2.1
  have hpeak (n : ℕ) (ω : (c n).Sample) :
      (∑ i, (c n).signal ω i ^ 2) ≤ (n : ℝ) * P := by
    cases n with
    | zero => exact hz.2.2.2 ω
    | succ n => exact (hc n).2.2.2 ω
  let leak (n : ℕ) := (blockMutualInformation (c n).eveLaw).toReal
  have hleak (n : ℕ) : leak n ≤ d n ^ 2 / (2 * B) := by
    cases n with
    | zero =>
      change (blockMutualInformation (zeroRateCode 0 Q 0 B hP.le).eveLaw).toReal ≤ _
      rw [hz.2.2.1]
      positivity
    | succ n => exact (hc n).2.2.1
  have hdlim : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hbound : Tendsto (fun n => d n ^ 2 / (2 * B)) atTop (𝓝 0) := by
    simpa using (hdlim.pow 2).div_const (2 * B)
  have hl : Tendsto leak atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ => ENNReal.toReal_nonneg) hleak
  have hnorm (n : ℕ) : (c n).leakage ≤ leak n := by
    change leak n / (n : ℝ) ≤ leak n
    cases n with
    | zero =>
      rw [Nat.cast_zero, div_zero]
      exact ENNReal.toReal_nonneg
    | succ n => exact div_le_self ENNReal.toReal_nonneg (by exact_mod_cast Nat.succ_pos n)
  have hnonneg (n : ℕ) : 0 ≤ (c n).leakage :=
    div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg n)
  exact ⟨c, hsizes, herror, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hl hnonneg hnorm, hl, hpeak⟩

private theorem rateSup_eq_top (p : ℝ → Prop) (hp : ∀ r : ℝ, 0 ≤ r → p r) :
    (⨆ r : {r : ℝ // p r}, ENNReal.ofReal r.val) = ⊤ := by
  let y := ⨆ r : {r : ℝ // p r}, ENNReal.ofReal r.val
  change y = ⊤
  by_contra hy
  let r : ℝ := y.toReal + 1
  have hr : 0 ≤ r := by positivity
  have hle : ENNReal.ofReal r ≤ y :=
    le_iSup (fun t : {t : ℝ // p t} => ENNReal.ofReal t.val) ⟨r, hp r hr⟩
  have h := ENNReal.toReal_mono hy hle
  rw [ENNReal.toReal_ofReal hr] at h
  change y.toReal + 1 ≤ y.toReal at h
  linarith

/-- Weak and strong operational secrecy capacities are both infinite in the
positive-power noiseless-Bob, noisy-Eve regime of Theorem 1(4). -/
theorem noiseless_secrecy_capacities {P Q B : ℝ} (hP : 0 < P) (_hQ : 0 ≤ Q) (hB : 0 < B) :
    (⨆ r : {r : ℝ // WeaklySecretlyAchievable P Q 0 B r}, ENNReal.ofReal r.val) = ⊤ ∧
    (⨆ r : {r : ℝ // StronglySecretlyAchievable P Q 0 B r}, ENNReal.ofReal r.val) = ⊤ := by
  have hs (r : ℝ) (hr : 0 ≤ r) : StronglySecretlyAchievable P Q 0 B r := by
    obtain ⟨c, hsize, herror, hleak, hstrong, _⟩ := noiseless_rate_codes (Q := Q) hP hB hr
    have he : Tendsto (fun n => (c n).error) atTop (𝓝 0) := by
      simp only [herror]
      exact tendsto_const_nhds
    exact ⟨hr, c, Eventually.of_forall hsize, he, hleak, hstrong⟩
  refine ⟨rateSup_eq_top _ (fun r hr => ?_), rateSup_eq_top _ hs⟩
  obtain ⟨hr', c, hsize, herror, hleak, _⟩ := hs r hr
  exact ⟨hr', c, hsize, herror, hleak⟩

end

open Lean in
run_cmd do
  for decl in #[``noiselessSpacing_pos, ``noiselessSpacing_power, ``noiseless_rate_codes,
      ``rateSup_eq_top, ``noiseless_secrecy_capacities] do
    let axioms ← collectAxioms decl
    let bad := axioms.filter (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound)
    unless bad.isEmpty do
      throwError "{decl} depends on disallowed axioms: {bad}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

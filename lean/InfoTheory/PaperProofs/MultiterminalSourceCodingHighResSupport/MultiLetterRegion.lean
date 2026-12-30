import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MultiLetterFourier
import InfoTheory.Known.Operational
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

open scoped BigOperators Topology
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.MultiterminalSourceCoding InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-- Expected per-symbol Hamming distortion for a block source recovered from a message. -/
noncomputable def blockAverageDistortion {k : ℕ} {S M : Type*} [Fintype S] [Fintype M]
    (Q : ProbDist (S × M)) (source : S → Fin k → Bool) (decode : M → Fin k → Bool) : ℝ :=
  (∑ i : Fin k, ∑ sm : S × M, Q.pmf sm * binHamming.dist (source sm.1 i) (decode sm.2 i)) / k

private theorem bit_distortion_advantage {S M : Type*} [Fintype S] [Fintype M]
    (Q : ProbDist (S × M)) (source : S → Bool) (decode : M → Bool) :
    1 - 2 * (∑ sm : S × M, Q.pmf sm * binHamming.dist (source sm.1) (decode sm.2)) ≤
      ∑ m : M, |∑ s : S, Q.pmf (s, m) * boolSign (source s)| := by
  have hpoint (s d : Bool) : 1 - 2 * binHamming.dist s d = boolSign s * boolSign d := by
    cases s <;> cases d <;> norm_num [binHamming, boolSign]
  calc
    _ = ∑ sm : S × M, Q.pmf sm * (boolSign (source sm.1) * boolSign (decode sm.2)) := by
      rw [← Q.sum_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun sm _ => ?_
      rw [← hpoint]
      ring
    _ = ∑ m : M, (∑ s : S, Q.pmf (s, m) * boolSign (source s)) * boolSign (decode m) := by
      rw [Fintype.sum_prod_type_right]
      simp_rw [Finset.sum_mul, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun m _ => by
      calc
        _ ≤ |(∑ s : S, Q.pmf (s, m) * boolSign (source s)) * boolSign (decode m)| := le_abs_self _
        _ = _ := by rw [abs_mul, boolSign_abs, mul_one]

private theorem block_distortion_advantage {k : ℕ} (hk : 0 < k)
    {S M : Type*} [Fintype S] [Fintype M]
    (Q : ProbDist (S × M)) (source : S → Fin k → Bool) (decode : M → Fin k → Bool) :
    1 - 2 * blockAverageDistortion Q source decode ≤
      (∑ i : Fin k, ∑ m : M, |∑ s : S, Q.pmf (s, m) * boolSign (source s i)|) / k := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    bit_distortion_advantage Q (fun s => source s i) (fun m => decode m i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  unfold blockAverageDistortion
  calc
    _ = (k : ℝ) - 2 * ∑ i : Fin k, ∑ sm : S × M,
          Q.pmf sm * binHamming.dist (source sm.1 i) (decode sm.2 i) := by field_simp
    _ ≤ _ := h

/-- The two expected Hamming distortions lower-bound the normalized Fourier MAP advantage. -/
theorem btBlock_distortions_le_advantage {k : ℕ} (hk : 0 < k)
    {U V : Type*} [Fintype U] [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V)
    (g₁ g₂ : U × V → Fin k → Bool) :
    let Q := btBlockJoint p hp0 hp1 W₁ W₂
    2 - 2 * (blockAverageDistortion Q Prod.fst g₁ + blockAverageDistortion Q Prod.snd g₂) ≤
      btBlockAdvantage p hp0 hp1 W₁ W₂ / k := by
  intro Q
  have h₁ := block_distortion_advantage hk Q Prod.fst g₁
  have h₂ := block_distortion_advantage hk Q Prod.snd g₂
  unfold btBlockAdvantage
  rw [Finset.sum_add_distrib, add_div]
  simp only [Fintype.sum_prod_type] at h₁ h₂ ⊢
  linarith

/-- Upper bound on twice the total distortion improvement, as a function of nats per symbol. -/
noncomputable def btBlockRateBound (ρ : ℝ) (k : ℕ) (R : ℝ) : ℝ :=
  gRho ρ * Real.sqrt (2 * R) + 10 * (k : ℝ) * (1 + ρ) ^ k * R

private theorem btBlockRateBound_mono {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ} {R S : ℝ} (h : R ≤ S) :
    btBlockRateBound ρ k R ≤ btBlockRateBound ρ k S := by
  unfold btBlockRateBound
  have hg : 0 ≤ gRho ρ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hc : 0 ≤ 10 * (k : ℝ) * (1 + ρ) ^ k := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hg)
    (mul_le_mul_of_nonneg_left h hc)

/-- Theorem 6 for a single pair of block test channels and any decoder. -/
theorem multiletter_distortion_bound {k : ℕ} (hk : 0 < k)
    {U V : Type*} [Fintype U] [Fintype V] {p R D₁ D₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V)
    (g₁ g₂ : U × V → Fin k → Bool)
    (h₁ : blockAverageDistortion (btBlockJoint p hp0 (by linarith) W₁ W₂) Prod.fst g₁ ≤ D₁)
    (h₂ : blockAverageDistortion (btBlockJoint p hp0 (by linarith) W₁ W₂) Prod.snd g₂ ≤ D₂)
    (hR : Real.log 2 * mutualInfo (btBlockJoint p hp0 (by linarith) W₁ W₂) / (k : ℝ) ≤ R) :
    2 - 2 * (D₁ + D₂) ≤ btBlockRateBound (rho p) k R := by
  have hρ : 0 ≤ rho p := by unfold rho; linarith
  calc
    _ ≤ 2 - 2 * (blockAverageDistortion (btBlockJoint p hp0 (by linarith) W₁ W₂) Prod.fst g₁ +
        blockAverageDistortion (btBlockJoint p hp0 (by linarith) W₁ W₂) Prod.snd g₂) := by linarith
    _ ≤ btBlockAdvantage p hp0 (by linarith) W₁ W₂ / (k : ℝ) :=
      btBlock_distortions_le_advantage hk hp0 (by linarith) W₁ W₂ g₁ g₂
    _ ≤ _ := (multiletter_fourier_obstruction hk hp0 hp1 W₁ W₂).trans
      (btBlockRateBound_mono hρ hR)

/-- The sum-rate lower constraints of the block Berger–Tung region before time-sharing.
Rates are in nats per letter; first and second distortion limits are tracked separately. -/
def btBlockSumRateTriples {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ (m₁ m₂ : ℕ) (W₁ : (Fin k → Bool) → ProbDist (Fin m₁))
      (W₂ : (Fin k → Bool) → ProbDist (Fin m₂)) (g₁ g₂ : Fin m₁ × Fin m₂ → Fin k → Bool),
    let Q := btBlockJoint p hp0 hp1 W₁ W₂
    Real.log 2 * mutualInfo Q / (k : ℝ) ≤ z.1 ∧
    blockAverageDistortion Q Prod.fst g₁ ≤ z.2.1 ∧
    blockAverageDistortion Q Prod.snd g₂ ≤ z.2.2}

private theorem btBlockRateBound_continuous (ρ : ℝ) (k : ℕ) :
    Continuous (btBlockRateBound ρ k) := by
  unfold btBlockRateBound
  fun_prop

private theorem btBlockRateBound_concave (ρ : ℝ) (k : ℕ) :
    ConcaveOn ℝ (Ici 0) (btBlockRateBound ρ k) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hs := Real.strictConcaveOn_sqrt.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hs ⊢
  have hg : 0 ≤ gRho ρ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  unfold btBlockRateBound
  simp only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hg (Real.sqrt_nonneg 2))]

/-- Theorem 6 extends to the closed convex hull of block test-channel points. This hull
imposes the sum-rate constraint, which every point of the Berger–Tung inner bound satisfies. -/
theorem multiletter_timesharing_bound {k : ℕ} (hk : 0 < k)
    {p R D₁ D₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (h : (R, D₁, D₂) ∈ closure (convexHull ℝ (btBlockSumRateTriples (k := k) hp0 (by linarith)))) :
    0 ≤ R ∧ 2 - 2 * (D₁ + D₂) ≤ btBlockRateBound (rho p) k R := by
  let G := btBlockRateBound (rho p) k
  let C : Set (ℝ × ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 2 - 2 * (z.2.1 + z.2.2) ≤ G z.1}
  have hbase : btBlockSumRateTriples (k := k) hp0 (by linarith) ⊆ C := by
    intro z hz
    rcases hz with ⟨_, _, W₁, W₂, g₁, g₂, hR, h₁, h₂⟩
    exact ⟨(div_nonneg (mul_nonneg (Real.log_nonneg one_le_two) (mutualInfo_nonneg _))
      (Nat.cast_nonneg _)).trans hR, multiletter_distortion_bound hk hp0 hp1 W₁ W₂ g₁ g₂ h₁ h₂ hR⟩
  have hC_closed : IsClosed C := by
    have hL : Continuous (fun z : ℝ × ℝ × ℝ => 2 - 2 * (z.2.1 + z.2.2)) := by fun_prop
    have hG : Continuous G := btBlockRateBound_continuous _ _
    exact (isClosed_le continuous_const continuous_fst).inter (isClosed_le hL (hG.comp continuous_fst))
  have hC_convex : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ x.1 ∧ 2 - 2 * (x.2.1 + x.2.2) ≤ G x.1 at hx
    change 0 ≤ y.1 ∧ 2 - 2 * (y.2.1 + y.2.2) ≤ G y.1 at hy
    have hg := (btBlockRateBound_concave (rho p) k).2 (x := x.1) (y := y.1) hx.1 hy.1 ha hb hab
    change 0 ≤ a * x.1 + b * y.1 ∧
      2 - 2 * ((a * x.2.1 + b * y.2.1) + (a * x.2.2 + b * y.2.2)) ≤ G (a * x.1 + b * y.1)
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    change a * G x.1 + b * G y.1 ≤ G (a * x.1 + b * y.1) at hg
    have hlin := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    nlinarith [hlin, hg]
  exact closure_minimal (convexHull_min hbase hC_convex) hC_closed h

/-- Theorem 6's explicit lower bound at symmetric distortion in the time-sharing closure. -/
theorem multiletter_symmetric_timesharing_bound {k : ℕ} (hk : 0 < k)
    {p R ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (h : (R, 1 / 2 - ε, 1 / 2 - ε) ∈
      closure (convexHull ℝ (btBlockSumRateTriples (k := k) hp0 (by linarith)))) :
    0 ≤ R ∧ 4 * ε ≤ btBlockRateBound (rho p) k R := by
  obtain ⟨hR, hbound⟩ := multiletter_timesharing_bound hk hp0 hp1 h
  exact ⟨hR, by linarith⟩

/-- The leading-order bound of Theorem 6 in bits, uniform along filters of block lengths
with `k * (1 + ρ)^k * ε → 0`. The rate is given in nats per symbol. -/
theorem multiletter_asymptotic_bits {ι : Type*} {l : Filter ι} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ι → ℕ) (ε R : ι → ℝ)
    (hε : ∀ᶠ i in l, 0 ≤ ε i) (hR : ∀ᶠ i in l, 0 ≤ R i)
    (hbound : ∀ᶠ i in l, 4 * ε i ≤ btBlockRateBound ρ (k i) (R i))
    (hsmall : Tendsto (fun i => (k i : ℝ) * (1 + ρ) ^ k i * ε i) l (𝓝 0)) :
    ∀ η > 0, ∀ᶠ i in l, (2 / (kappa ρ * Real.log 2) - η) * (ε i) ^ 2 ≤ R i / Real.log 2 := by
  intro η hη
  have hκ : 0 < kappa ρ := by unfold kappa; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let δ : ι → ℝ := fun i => 10 * (k i : ℝ) * (1 + ρ) ^ k i * (2 / kappa ρ) * ε i
  have hδ : Tendsto δ l (𝓝 0) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ι => 10 * (2 / kappa ρ)) l
      (𝓝 (10 * (2 / kappa ρ)))).mul hsmall
    rw [mul_zero] at ht
    convert ht using 1
    ext i
    dsimp [δ]
    ring
  have hδtiny : ∀ᶠ i in l, δ i ≤ 2 := hδ.eventually_le_const (by norm_num)
  let coef : ℝ → ℝ := fun d => (4 - d) ^ 2 / (8 * kappa ρ * Real.log 2)
  have hcoef_cont : Continuous coef := by dsimp [coef]; fun_prop
  have hcoef0 : coef 0 = 2 / (kappa ρ * Real.log 2) := by
    dsimp [coef]; field_simp [hκ.ne', hlog.ne']; ring
  have hcoef := hcoef_cont.continuousAt.tendsto.comp hδ
  rw [hcoef0] at hcoef
  have hcoeflow : ∀ᶠ i in l, 2 / (kappa ρ * Real.log 2) - η ≤ coef (δ i) :=
    hcoef.eventually_const_le (by linarith)
  filter_upwards [hε, hR, hbound, hδtiny, hcoeflow] with i hεi hRi hbi hδi hcli
  have hstep := multiletter_asymptotic_lower hρ0 hρ1 hεi hRi
    (c := 10 * (k i : ℝ) * (1 + ρ) ^ k i) (by positivity) hbi hδi
  calc
    _ ≤ coef (δ i) * (ε i) ^ 2 := mul_le_mul_of_nonneg_right hcli (sq_nonneg _)
    _ = (((4 - δ i) ^ 2 / (8 * kappa ρ)) * (ε i) ^ 2) / Real.log 2 := by
      dsimp [coef]; ring
    _ ≤ R i / Real.log 2 := div_le_div_of_nonneg_right hstep hlog.le

/-- Expected per-symbol Hamming distortion for a deterministic block code. -/
noncomputable def blockCodeDistortion {k : ℕ} {M : Type*}
    (P : ProbDist ((Fin k → Bool) × (Fin k → Bool)))
    (source : ((Fin k → Bool) × (Fin k → Bool)) → Fin k → Bool)
    (messages : ((Fin k → Bool) × (Fin k → Bool)) → M) (decode : M → Fin k → Bool) : ℝ :=
  (∑ i : Fin k, ∑ xy : (Fin k → Bool) × (Fin k → Bool),
    P.pmf xy * binHamming.dist (source xy i) (decode (messages xy) i)) / k

private theorem btBlock_dirac_distortion {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc₁ : (Fin k → Bool) → U) (enc₂ : (Fin k → Bool) → V)
    (source : ((Fin k → Bool) × (Fin k → Bool)) → Fin k → Bool)
    (decode : U × V → Fin k → Bool) :
    blockAverageDistortion (btBlockJoint p hp0 hp1 (fun x => diracDist (enc₁ x))
      (fun y => diracDist (enc₂ y))) source decode =
      blockCodeDistortion (dsbsBlockDist k p hp0 hp1) source
        (fun xy => (enc₁ xy.1, enc₂ xy.2)) decode := by
  classical
  unfold blockAverageDistortion blockCodeDistortion
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [Finset.sum_eq_single (enc₁ xy.1, enc₂ xy.2)]
  · simp [btBlockJoint, diracDist]
  · intro uv _ huv
    by_cases h₁ : uv.1 = enc₁ xy.1
    · have h₂ : uv.2 ≠ enc₂ xy.2 := fun h₂ => huv (Prod.ext h₁ h₂)
      simp [btBlockJoint, diracDist, h₂]
    · simp [btBlockJoint, diracDist, h₁]
  · simp

/-- Theorem 6 for deterministic, separate encoders and a joint block decoder. The two
message alphabets have at most `exp(k * Rᵢ)` symbols when rates are in nats per letter. -/
theorem multiletter_deterministic_code_bound {k : ℕ} (hk : 0 < k)
    {U V : Type*} [Fintype U] [Fintype V] {p R₁ R₂ D₁ D₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (enc₁ : (Fin k → Bool) → U) (enc₂ : (Fin k → Bool) → V)
    (dec₁ dec₂ : U × V → Fin k → Bool)
    (hsize₁ : Real.log (Fintype.card U) / (k : ℝ) ≤ R₁)
    (hsize₂ : Real.log (Fintype.card V) / (k : ℝ) ≤ R₂)
    (hD₁ : blockCodeDistortion (dsbsBlockDist k p hp0 (by linarith)) Prod.fst
      (fun xy => (enc₁ xy.1, enc₂ xy.2)) dec₁ ≤ D₁)
    (hD₂ : blockCodeDistortion (dsbsBlockDist k p hp0 (by linarith)) Prod.snd
      (fun xy => (enc₁ xy.1, enc₂ xy.2)) dec₂ ≤ D₂) :
    2 - 2 * (D₁ + D₂) ≤ btBlockRateBound (rho p) k (R₁ + R₂) := by
  classical
  let _ : Nonempty U := ⟨enc₁ fun _ => false⟩
  let _ : Nonempty V := ⟨enc₂ fun _ => false⟩
  let W₁ : (Fin k → Bool) → ProbDist U := fun x => diracDist (enc₁ x)
  let W₂ : (Fin k → Bool) → ProbDist V := fun y => diracDist (enc₂ y)
  have hD₁' := (btBlock_dirac_distortion hp0 (by linarith) enc₁ enc₂ Prod.fst dec₁).trans_le hD₁
  have hD₂' := (btBlock_dirac_distortion hp0 (by linarith) enc₁ enc₂ Prod.snd dec₂).trans_le hD₂
  refine multiletter_distortion_bound hk hp0 hp1 W₁ W₂ dec₁ dec₂ hD₁' hD₂' ?_
  let Q := btBlockJoint p hp0 (by linarith) W₁ W₂
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcardU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hcardV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hI := (mutualInfo_le_entropy_snd Q).trans (shannonEntropy_le_log2_card Q.snd)
  have hlogcard : Real.log (Fintype.card (U × V)) =
      Real.log (Fintype.card U) + Real.log (Fintype.card V) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hcardU.ne' hcardV.ne']
  calc
    _ ≤ Real.log (Fintype.card (U × V)) / (k : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
      have hh := mul_le_mul_of_nonneg_left hI hlog.le
      unfold log2 at hh
      rw [show Real.log 2 * (Real.log (Fintype.card (U × V)) / Real.log 2) =
        Real.log (Fintype.card (U × V)) by field_simp] at hh
      exact hh
    _ ≤ R₁ + R₂ := by rw [hlogcard, add_div]; exact add_le_add hsize₁ hsize₂

/-- Block Berger–Tung points with both individual rate constraints and the sum constraint.
The coordinates are `(R₁, R₂, D₁, D₂)`, with rates in nats per letter. -/
def btBlockRateDistortionPoints {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | ∃ (m₁ m₂ : ℕ) (W₁ : (Fin k → Bool) → ProbDist (Fin m₁))
      (W₂ : (Fin k → Bool) → ProbDist (Fin m₂)) (g₁ g₂ : Fin m₁ × Fin m₂ → Fin k → Bool),
    let Q := btBlockJoint p hp0 hp1 W₁ W₂
    Real.log 2 * condMutualInfo (Q.map (fun t => (t.1.1, t.2.1, t.2.2))) / (k : ℝ) ≤ z.1 ∧
    Real.log 2 * condMutualInfo (Q.map (fun t => (t.1.2, t.2.2, t.2.1))) / (k : ℝ) ≤ z.2.1 ∧
    Real.log 2 * mutualInfo Q / (k : ℝ) ≤ z.1 + z.2.1 ∧
    blockAverageDistortion Q Prod.fst g₁ ≤ z.2.2.1 ∧
    blockAverageDistortion Q Prod.snd g₂ ≤ z.2.2.2}

private theorem btBlock_closed_region_sum_rates {k : ℕ} {p R₁ R₂ D₁ D₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : (R₁, R₂, D₁, D₂) ∈ closure (convexHull ℝ (btBlockRateDistortionPoints (k := k) hp0 hp1))) :
    (R₁ + R₂, D₁, D₂) ∈ closure (convexHull ℝ (btBlockSumRateTriples (k := k) hp0 hp1)) := by
  let proj : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun z => (z.1 + z.2.1, z.2.2.1, z.2.2.2)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro a x; ext <;> simp [mul_add] }
  have hcont : Continuous proj := by
    change Continuous (fun z : ℝ × ℝ × ℝ × ℝ => (z.1 + z.2.1, z.2.2.1, z.2.2.2))
    fun_prop
  have hsub : proj '' btBlockRateDistortionPoints (k := k) hp0 hp1 ⊆
      btBlockSumRateTriples (k := k) hp0 hp1 := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with ⟨m₁, m₂, W₁, W₂, g₁, g₂, _, _, hR, h₁, h₂⟩
    exact ⟨m₁, m₂, W₁, W₂, g₁, g₂, hR, h₁, h₂⟩
  have hm := image_closure_subset_closure_image hcont
    (show proj (R₁, R₂, D₁, D₂) ∈ proj '' closure (convexHull ℝ (btBlockRateDistortionPoints (k := k) hp0 hp1))
      from ⟨_, h, rfl⟩)
  rw [LinearMap.image_convexHull] at hm
  exact closure_mono (convexHull_mono hsub) hm

/-- The printed symmetric distortion inequality for the full block Berger–Tung region. -/
theorem multiletter_berger_tung_closure_bound {k : ℕ} (hk : 0 < k) {p R₁ R₂ ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (h : (R₁, R₂, 1 / 2 - ε, 1 / 2 - ε) ∈
      closure (convexHull ℝ (btBlockRateDistortionPoints (k := k) hp0 (by linarith)))) :
    0 ≤ R₁ + R₂ ∧ 4 * ε ≤ btBlockRateBound (rho p) k (R₁ + R₂) :=
  multiletter_symmetric_timesharing_bound hk hp0 hp1 (btBlock_closed_region_sum_rates hp0 (by linarith) h)

/-- Feasible total rates in the full time-sharing closure at symmetric distortion. -/
def btBlockBergerTungSymmetricRates (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) : Set ℝ :=
  {R | ∃ R₁ R₂ : ℝ, R = R₁ + R₂ ∧ (R₁, R₂, 1 / 2 - ε, 1 / 2 - ε) ∈
    closure (convexHull ℝ (btBlockRateDistortionPoints (k := k) hp0 hp1))}

private theorem btBlockBergerTungSymmetricRates_nonempty {k : ℕ} {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : ε ≤ 1 / 2) :
    (btBlockBergerTungSymmetricRates k hp0 hp1 ε).Nonempty := by
  classical
  let e := Fintype.equivFin (Fin k → Bool)
  let W : (Fin k → Bool) → ProbDist (Fin (Fintype.card (Fin k → Bool))) := fun x => diracDist (e x)
  let g₁ := fun uv : Fin (Fintype.card (Fin k → Bool)) × Fin (Fintype.card (Fin k → Bool)) =>
    e.symm uv.1
  let g₂ := fun uv : Fin (Fintype.card (Fin k → Bool)) × Fin (Fintype.card (Fin k → Bool)) =>
    e.symm uv.2
  let Q := btBlockJoint p hp0 hp1 W W
  let a := Real.log 2 * condMutualInfo (Q.map (fun t => (t.1.1, t.2.1, t.2.2))) / (k : ℝ)
  let b := Real.log 2 * condMutualInfo (Q.map (fun t => (t.1.2, t.2.2, t.2.1))) / (k : ℝ)
  let S := Real.log 2 * mutualInfo Q / (k : ℝ)
  let R₁ := max 0 a + max 0 S
  let R₂ := max 0 b
  have ha : a ≤ R₁ := by dsimp [R₁]; linarith [le_max_right (0 : ℝ) a, le_max_left (0 : ℝ) S]
  have hb : b ≤ R₂ := le_max_right _ _
  have hS : S ≤ R₁ + R₂ := by
    dsimp [R₁, R₂]; linarith [le_max_right (0 : ℝ) S, le_max_left (0 : ℝ) a, le_max_left (0 : ℝ) b]
  refine ⟨R₁ + R₂, R₁, R₂, rfl, subset_closure (subset_convexHull ℝ _ ?_)⟩
  refine ⟨_, _, W, W, g₁, g₂, ha, hb, hS, ?_, ?_⟩
  · rw [btBlock_dirac_distortion hp0 hp1 e e Prod.fst g₁]
    simpa [g₁, blockCodeDistortion, binHamming] using (sub_nonneg.mpr hε)
  · rw [btBlock_dirac_distortion hp0 hp1 e e Prod.snd g₂]
    simpa [g₂, blockCodeDistortion, binHamming] using (sub_nonneg.mpr hε)

/-- Rates in the closed convex hull of the sum-rate constraints at distortion `1/2 - ε`. -/
def btBlockSymmetricRates (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) : Set ℝ :=
  {R | (R, 1 / 2 - ε, 1 / 2 - ε) ∈ closure (convexHull ℝ (btBlockSumRateTriples (k := k) hp0 hp1))}

private theorem btBlockSymmetricRates_nonempty {k : ℕ} {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε : ε ≤ 1 / 2) : (btBlockSymmetricRates k hp0 hp1 ε).Nonempty := by
  obtain ⟨_, R₁, R₂, rfl, h⟩ := btBlockBergerTungSymmetricRates_nonempty (k := k) hp0 hp1 hε
  exact ⟨R₁ + R₂, btBlock_closed_region_sum_rates hp0 hp1 h⟩

private theorem btBlockSymmetricRates_minimum {k : ℕ} (hk : 0 < k) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hε : ε ≤ 1 / 2) :
    let S := btBlockSymmetricRates k hp0 (by linarith) ε
    IsLeast S (sInf S) := by
  intro S
  have hC : IsClosed S := isClosed_closure.preimage (by
    change Continuous (fun R : ℝ => (R, (1 / 2 : ℝ) - ε, (1 / 2 : ℝ) - ε))
    fun_prop)
  have hb : BddBelow S := ⟨0, fun _ h => (multiletter_symmetric_timesharing_bound hk hp0 hp1 h).1⟩
  exact ⟨hC.csInf_mem (btBlockSymmetricRates_nonempty hp0 (by linarith) hε) hb,
    fun _ h => csInf_le hb h⟩

/-- Theorem 6's leading lower bound for the minimum at symmetric distortion, in bits.
It holds along all paths of blocklengths with `k * (1 + ρ)^k * ε → 0`. -/
theorem multiletter_minimum_bits_asymptotic {ι : Type*} {l : Filter ι}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ι → ℕ) (ε : ι → ℝ)
    (hk : ∀ᶠ i in l, 0 < k i) (hε : ∀ᶠ i in l, ε i ∈ Set.Icc 0 (1 / 2))
    (hsmall : Tendsto (fun i => (k i : ℝ) * (1 + rho p) ^ k i * ε i) l (𝓝 0)) :
    ∀ η > 0, ∀ᶠ i in l,
      (2 / (kappa (rho p) * Real.log 2) - η) * (ε i) ^ 2 ≤
        sInf (btBlockSymmetricRates (k i) hp0 (by linarith) (ε i)) / Real.log 2 := by
  have hρ0 : 0 ≤ rho p := by unfold rho; linarith
  have hρ1 : rho p ≤ 1 := by unfold rho; linarith
  let R := fun i => sInf (btBlockSymmetricRates (k i) hp0 (by linarith) (ε i))
  have h : ∀ᶠ i in l, 0 ≤ R i ∧ 4 * ε i ≤ btBlockRateBound (rho p) (k i) (R i) := by
    filter_upwards [hk, hε] with i hki hεi
    exact multiletter_symmetric_timesharing_bound hki hp0 hp1
      (btBlockSymmetricRates_minimum hki hp0 hp1 hεi.2).1
  exact multiletter_asymptotic_bits hρ0 hρ1 k ε R (hε.mono fun _ hi => hi.1)
    (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2) hsmall

/-- The uniform low-rate bound for the infimum of the full block Berger–Tung sum-rate region. -/
theorem multiletter_berger_tung_minimum_bits_asymptotic {ι : Type*} {l : Filter ι}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ι → ℕ) (ε : ι → ℝ)
    (hk : ∀ᶠ i in l, 0 < k i) (hε : ∀ᶠ i in l, ε i ∈ Set.Icc 0 (1 / 2))
    (hsmall : Tendsto (fun i => (k i : ℝ) * (1 + rho p) ^ k i * ε i) l (𝓝 0)) :
    ∀ η > 0, ∀ᶠ i in l,
      (2 / (kappa (rho p) * Real.log 2) - η) * (ε i) ^ 2 ≤
        sInf (btBlockBergerTungSymmetricRates (k i) hp0 (by linarith) (ε i)) / Real.log 2 := by
  intro η hη
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := multiletter_minimum_bits_asymptotic hp0 hp1 k ε hk hε hsmall η hη
  filter_upwards [h, hk, hε] with i hi hki hεi
  rw [le_div_iff₀ hlog]
  refine le_csInf (btBlockBergerTungSymmetricRates_nonempty hp0 (by linarith) hεi.2) ?_
  rintro R ⟨R₁, R₂, rfl, hR⟩
  have hmem := btBlock_closed_region_sum_rates hp0 (by linarith) hR
  have hmin := (btBlockSymmetricRates_minimum hki hp0 hp1 hεi.2).2 hmem
  exact (le_div_iff₀ hlog).mp (hi.trans (div_le_div_of_nonneg_right hmin hlog.le))

/-- In particular, at any fixed positive blocklength the minimum sum rate has the same lower
leading coefficient as the single-letter bound. -/
theorem multiletter_fixed_blocklength_asymptotic {ι : Type*} {l : Filter ι} {k : ℕ}
    (hk : 0 < k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (ε : ι → ℝ)
    (hε : ∀ᶠ i in l, ε i ∈ Set.Icc 0 (1 / 2)) (hlim : Tendsto ε l (𝓝 0)) :
    ∀ η > 0, ∀ᶠ i in l,
      (2 / (kappa (rho p) * Real.log 2) - η) * (ε i) ^ 2 ≤
        sInf (btBlockBergerTungSymmetricRates k hp0 (by linarith) (ε i)) / Real.log 2 := by
  refine multiletter_berger_tung_minimum_bits_asymptotic hp0 hp1 (fun _ => k) ε
    (Eventually.of_forall fun _ => hk) hε ?_
  simpa only [mul_zero] using (tendsto_const_nhds (x := (k : ℝ) * (1 + rho p) ^ k)).mul hlim

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

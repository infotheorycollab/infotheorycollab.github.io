import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.BsmsCurve
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.EntropyTools

/-!
# Achievability for the BSMS: reveal-and-hold coders with a Sturmian schedule
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Bool} {p : ℝ}

lemma measurable_xor {A B : Ω → Bool} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω => xor (A ω) (B ω)) :=
  (measurable_of_finite (fun z : Bool × Bool => xor z.1 z.2)).comp (hA.prodMk hB)

/-- `j`-step flip probability. -/
lemma flip_prob (hX : IsBSMS μ p X) (s j : ℕ) :
    μ.real ((fun ω => xor (X (s + j) ω) (X s ω)) ⁻¹' {true}) = pk p j := by
  induction j with
  | zero => simp [pk]
  | succ j ih =>
    set A : Ω → Bool := fun ω => xor (X (s + j) ω) (X s ω)
    set B : Ω → Bool := fun ω => xor (X (s + j + 1) ω) (X (s + j) ω)
    have hA : Measurable A := measurable_xor (hX.measurable _) (hX.measurable _)
    have hB : Measurable B := measurable_xor (hX.measurable _) (hX.measurable _)
    have hind : IndepFun A B μ := by
      have hm : Measurable (fun x : Fin (s + j + 1) → Bool =>
          xor (x (Fin.last _)) (x ⟨s, by omega⟩)) := measurable_of_finite _
      exact (hX.indep (s + j)).comp hm measurable_id
    have hBp : μ.real (B ⁻¹' {true}) = p := by
      rw [← hX.flip (s + j)]; congr 1; ext ω
      simp only [B, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      cases X (s + j + 1) ω <;> cases X (s + j) ω <;> simp
    have compl : ∀ {C : Ω → Bool}, Measurable C → μ.real (C ⁻¹' {false}) = 1 - μ.real (C ⁻¹' {true}) := by
      intro C hC
      have h := probReal_add_probReal_compl (μ := μ) (hC (measurableSet_singleton true))
      have e : (C ⁻¹' {true})ᶜ = C ⁻¹' {false} := by ext ω; simp
      rw [e] at h; linarith
    have hprod : ∀ b c : Bool, μ.real (A ⁻¹' {b} ∩ B ⁻¹' {c}) = μ.real (A ⁻¹' {b}) * μ.real (B ⁻¹' {c}) := by
      intro b c
      have := hind.measure_inter_preimage_eq_mul {b} {c} (measurableSet_singleton _)
        (measurableSet_singleton _)
      simp only [measureReal_def, this, ENNReal.toReal_mul]
    have hsplit := measureReal_inter_add_diff (μ := μ)
      (s := (fun ω => xor (X (s + (j + 1)) ω) (X s ω)) ⁻¹' {true}) (hA (measurableSet_singleton true))
    have e1 : ((fun ω => xor (X (s + (j + 1)) ω) (X s ω)) ⁻¹' {true}) ∩ A ⁻¹' {true}
        = A ⁻¹' {true} ∩ B ⁻¹' {false} := by
      ext ω
      simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, ← add_assoc]
      cases X (s + j + 1) ω <;> cases X (s + j) ω <;> cases X s ω <;> simp
    have e2 : ((fun ω => xor (X (s + (j + 1)) ω) (X s ω)) ⁻¹' {true}) \ A ⁻¹' {true}
        = A ⁻¹' {false} ∩ B ⁻¹' {true} := by
      ext ω
      simp only [A, B, Set.mem_diff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        ← add_assoc]
      cases X (s + j + 1) ω <;> cases X (s + j) ω <;> cases X s ω <;> simp
    rw [e1, e2, hprod, hprod, compl hA, compl hB, hBp, ih] at hsplit
    rw [← hsplit]
    unfold pk; ring

/-! ### Hold coders for a general reveal schedule -/

/-- Index of the last reveal time not exceeding `n`. -/
def lastIdx (t : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun m => t m ≤ n) n

lemma lastIdx_spec {t : ℕ → ℕ} (h0 : t 0 = 0) (n : ℕ) : t (lastIdx t n) ≤ n :=
  Nat.findGreatest_spec (P := fun m => t m ≤ n) (Nat.zero_le n) (by simp [h0])

lemma lastIdx_eq {t : ℕ → ℕ} (h0 : t 0 = 0) (ht : StrictMono t) {m n : ℕ} (h1 : t m ≤ n)
    (h2 : n < t (m + 1)) : lastIdx t n = m := by
  apply le_antisymm
  · have h3 := (lastIdx_spec h0 n).trans_lt h2
    exact Nat.lt_succ_iff.1 (ht.lt_iff_lt.1 h3)
  · exact Nat.le_findGreatest ((ht.id_le m).trans h1) h1

/-- The deterministic causal coder that reveals the source at the times `t 0 < t 1 < …` and holds the
last revealed bit in between. -/
def holdCoder (t : ℕ → ℕ) (h0 : t 0 = 0) : CausalCoder Bool Bool where
  enc n x := x ⟨t (lastIdx t n), Nat.lt_succ_of_le (lastIdx_spec h0 n)⟩
  measurable_enc _ := measurable_of_finite _
  countable_range _ := Set.to_countable _

section Sched
variable {t : ℕ → ℕ} (h0 : t 0 = 0) (ht : StrictMono t)

include ht in
lemma holdCoder_out {m n : ℕ} (h1 : t m ≤ n) (h2 : n < t (m + 1)) (ω : Ω) :
    (holdCoder t h0).out X n ω = X (t m) ω := by
  show X (t (lastIdx t n)) ω = _
  rw [lastIdx_eq h0 ht h1 h2]

lemma meas_out (hX : IsBSMS μ p X) (n : ℕ) : Measurable ((holdCoder t h0).out X n) :=
  (holdCoder t h0).measurable_out hX.measurable n

include ht in
lemma hold_entropy_block (hX : IsBSMS μ p X) {m n : ℕ} (h1 : t m < n) (h2 : n ≤ t (m + 1)) :
    discEntropy μ (hist ((holdCoder t h0).out X) n)
      ≤ discEntropy μ (hist ((holdCoder t h0).out X) (t m + 1)) := by
  refine discEntropy_comp_le (measurable_hist (meas_out h0 hX) _) (Set.to_countable _)
    (measurable_hist (meas_out h0 hX) _) (Set.to_countable _)
    (fun v => fun i : Fin n => v ⟨min i (t m), by omega⟩) fun ω => ?_
  funext i
  simp only [hist]
  rcases le_total (i : ℕ) (t m) with h | h
  · simp [min_eq_left h]
  · rw [min_eq_right h, holdCoder_out h0 ht h (i.2.trans_le h2),
      holdCoder_out h0 ht le_rfl (ht (Nat.lt_succ_self m))]

include ht in
lemma hold_entropy_reveal (hX : IsBSMS μ p X) (m : ℕ) :
    discEntropy μ (hist ((holdCoder t h0).out X) (t m + 1))
      ≤ ENNReal.ofReal (log 2)
        + ∑ i ∈ Finset.range m, ENNReal.ofReal (binEntropy (pk p (t (i + 1) - t i))) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    have h := discEntropy_bool (μ := μ) (hX.measurable 0)
    rw [hX.init] at h
    have h2 : binEntropy (1 / 2) = log 2 := by simp
    rw [h2] at h
    rw [← h]
    refine discEntropy_comp_le (hX.measurable 0) (Set.to_countable _)
      (measurable_hist (meas_out h0 hX) _) (Set.to_countable _) (fun b => fun _ => b) fun ω => ?_
    funext i
    have hi : (i : ℕ) = 0 := by have := i.2; omega
    simp only [hist]
    rw [hi, holdCoder_out (m := 0) h0 ht (by omega) (by have := ht (show 0 < 0 + 1 by omega); rw [h0] at this; exact this), h0]
  | succ m ih =>
    have hlt : t m < t (m + 1) := ht (Nat.lt_succ_self m)
    set Z : Ω → Bool := fun ω => xor (X (t (m + 1)) ω) (X (t m) ω)
    have hZ : Measurable Z := measurable_xor (hX.measurable _) (hX.measurable _)
    have hZH : discEntropy μ Z = ENNReal.ofReal (binEntropy (pk p (t (m + 1) - t m))) := by
      rw [discEntropy_bool hZ, ← flip_prob hX (t m) (t (m + 1) - t m),
        show t m + (t (m + 1) - t m) = t (m + 1) by omega]
    rw [Finset.sum_range_succ, ← add_assoc]
    refine le_trans ?_ (add_le_add ih hZH.le)
    have hH := measurable_hist (meas_out (t := t) h0 hX) (t m + 1)
    refine le_trans ?_ (discEntropy_prod_le hH (Set.to_countable _) hZ (Set.to_countable _))
    refine discEntropy_comp_le (hH.prodMk hZ) (Set.to_countable _)
      (measurable_hist (meas_out h0 hX) _) (Set.to_countable _)
      (fun v => fun i : Fin (t (m + 1) + 1) =>
        if (i : ℕ) < t (m + 1) then v.1 ⟨min i (t m), by omega⟩
        else xor (v.1 ⟨t m, by omega⟩) v.2) fun ω => ?_
    funext i
    simp only [hist]
    split_ifs with hi
    · rcases le_total (i : ℕ) (t m) with h | h
      · simp [min_eq_left h]
      · rw [min_eq_right h, holdCoder_out h0 ht h hi, holdCoder_out h0 ht le_rfl hlt]
    · have hi' : (i : ℕ) = t (m + 1) := by have := i.2; omega
      rw [hi', holdCoder_out h0 ht le_rfl (ht (Nat.lt_succ_self _)),
        holdCoder_out h0 ht le_rfl hlt]
      simp only [Z]
      cases X (t (m + 1)) ω <;> cases X (t m) ω <;> simp

/-- Hamming distortion. -/
def hamming (x y : Bool) : ℝ := if x = y then 0 else 1

include ht in
lemma hold_dist_at (hX : IsBSMS μ p X) {m n : ℕ} (h1 : t m ≤ n) (h2 : n < t (m + 1)) :
    ∫⁻ ω, ENNReal.ofReal (hamming (X n ω) ((holdCoder t h0).out X n ω)) ∂μ
      = ENNReal.ofReal (pk p (n - t m)) := by
  have hZ : Measurable (fun ω => xor (X n ω) (X (t m) ω)) :=
    measurable_xor (hX.measurable _) (hX.measurable _)
  have e : (fun ω => ENNReal.ofReal (hamming (X n ω) ((holdCoder t h0).out X n ω)))
      = ((fun ω => xor (X n ω) (X (t m) ω)) ⁻¹' {true}).indicator 1 := by
    funext ω
    rw [holdCoder_out h0 ht h1 h2]
    unfold hamming
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
    cases X n ω <;> cases X (t m) ω <;> simp
  rw [e, lintegral_indicator_one (hZ (measurableSet_singleton _)),
    ← flip_prob hX (t m) (n - t m), show t m + (n - t m) = n by omega, ofReal_measureReal]

include ht in
lemma hold_dist_sum (hX : IsBSMS μ p X) (m : ℕ) :
    ∑ n ∈ Finset.range (t m), ∫⁻ ω, ENNReal.ofReal
        (hamming (X n ω) ((holdCoder t h0).out X n ω)) ∂μ
      = ∑ i ∈ Finset.range m, ENNReal.ofReal (cycErr p (t (i + 1) - t i)) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have hlt : t m < t (m + 1) := ht (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ, ← ih, ← Finset.sum_range_add_sum_Ico _ hlt.le]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range]
    unfold cycErr
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [hold_dist_at h0 ht hX (m := m) (by omega) (by omega)]
      congr 2; omega
    · intro j _
      rw [← flip_prob hX 0 j]; exact measureReal_nonneg

end Sched

/-! ### The Sturmian schedule -/

noncomputable def fl (α : ℝ) (m : ℕ) : ℕ := ⌊(m : ℝ) * α⌋₊

/-- Reveal times: cycle `m` has length `k` when `⌊(m+1)α⌋ > ⌊mα⌋` and `k+1` otherwise. -/
noncomputable def sched (k : ℕ) (α : ℝ) (m : ℕ) : ℕ := (k + 1) * m - fl α m

section Sturm
variable {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)

include hα0 hα1 in
lemma fl_step (m : ℕ) : fl α (m + 1) = fl α m ∨ fl α (m + 1) = fl α m + 1 := by
  have h1 : fl α m ≤ fl α (m + 1) := by
    refine Nat.floor_mono ?_; push_cast; nlinarith
  have h2 : fl α (m + 1) ≤ fl α m + 1 := by
    have h : fl α (m + 1) ≤ ⌊(m : ℝ) * α + 1⌋₊ := by
      refine Nat.floor_mono ?_; push_cast; nlinarith
    rwa [Nat.floor_add_one (by positivity)] at h
  omega

include hα0 hα1 in
lemma fl_le (m : ℕ) : fl α m ≤ m := by
  refine Nat.floor_le_of_le ?_
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

include hα0 hα1 in
lemma sched_add (k m : ℕ) : sched k α m + fl α m = (k + 1) * m := by
  have := fl_le hα0 hα1 m
  unfold sched
  have : fl α m ≤ (k + 1) * m := this.trans (by nlinarith)
  omega

include hα0 hα1 in
lemma sched_gap (k m : ℕ) : (fl α (m + 1) = fl α m + 1 ∧ sched k α (m + 1) - sched k α m = k)
    ∨ (fl α (m + 1) = fl α m ∧ sched k α (m + 1) - sched k α m = k + 1) := by
  have h1 := sched_add hα0 hα1 k m
  have h2 := sched_add hα0 hα1 k (m + 1)
  have e : (k + 1) * (m + 1) = (k + 1) * m + k + 1 := by ring
  rcases fl_step hα0 hα1 m with h | h
  · right; omega
  · left; omega

lemma sched_zero (k : ℕ) (α : ℝ) : sched k α 0 = 0 := by simp [sched]

include hα0 hα1 in
lemma sched_strictMono {k : ℕ} (hk : 1 ≤ k) : StrictMono (sched k α) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rcases sched_gap hα0 hα1 k m with h | h <;> omega

include hα0 hα1 in
/-- Sums over cycles split into the counts of the two cycle lengths. -/
lemma sum_gap (k : ℕ) {G : ℕ → ℝ} (hG : ∀ j, 0 ≤ G j) (m : ℕ) :
    ∑ i ∈ Finset.range m, ENNReal.ofReal (G (sched k α (i + 1) - sched k α i))
      = ENNReal.ofReal (fl α m * G k + (m - fl α m) * G (k + 1)) := by
  induction m with
  | zero => simp [fl]
  | succ m ih =>
    have h1 : ((fl α m : ℕ) : ℝ) ≤ m := by exact_mod_cast fl_le hα0 hα1 m
    have h2 : 0 ≤ (fl α m : ℝ) * G k + (m - fl α m) * G (k + 1) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG _)) (mul_nonneg (by linarith) (hG _))
    rw [Finset.sum_range_succ, ih, ← ENNReal.ofReal_add h2 (hG _)]
    congr 1
    rcases sched_gap hα0 hα1 k m with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> push_cast <;> ring

include hα0 in
lemma tendsto_fl : Tendsto (fun m : ℕ => (fl α m : ℝ) / m) atTop (𝓝 α) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hα0).comp tendsto_natCast_atTop_atTop
  refine h.congr fun m => ?_
  simp [fl, mul_comm]

end Sturm

lemma pk_nonneg (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (j : ℕ) : 0 ≤ pk p j := by
  rw [← stepIter_zero_right]; exact (stepIter_mem hp hp2 j ⟨le_rfl, by norm_num⟩).1

lemma pk_le (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (j : ℕ) : pk p j ≤ 1 / 2 := by
  rw [← stepIter_zero_right]; exact (stepIter_mem hp hp2 j ⟨le_rfl, by norm_num⟩).2

/-- Limits superior of a sequence controlled by the cycle index. -/
lemma limsup_le_of_index {u : ℕ → ℝ≥0∞} {b : ℕ → ℝ} {B : ℝ} {idx : ℕ → ℕ}
    (hidx : Tendsto idx atTop atTop) (hb : Tendsto b atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal (b (idx n))) : limsup u atTop ≤ ENNReal.ofReal B := by
  refine (limsup_le_limsup h).trans (le_of_eq ?_)
  exact ((ENNReal.continuous_ofReal.tendsto B).comp (hb.comp hidx)).limsup_eq

/-- **Achievability with exact attainment.** For `θ ∈ [0,1]` a deterministic reveal-and-hold coder
with cycle lengths `k` and `k+1` has distortion at most `θ D_k + (1-θ) D_{k+1}` and rate at most
`θ R_k + (1-θ) R_{k+1}` bits per sample. -/
theorem hold_achieves (hX : IsBSMS μ p X) (hp : 0 < p) (hp2 : p < 1 / 2) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      avgDist μ hamming X ((holdCoder (sched k α) (sched_zero k α)).out X)
        ≤ ENNReal.ofReal (θ * cornerD p k + (1 - θ) * cornerD p (k + 1)) ∧
      rateBits μ ((holdCoder (sched k α) (sched_zero k α)).out X)
        ≤ ENNReal.ofReal (θ * cornerR p k + (1 - θ) * cornerR p (k + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkθ : 0 < k + θ := by linarith
  set α := θ * (k + 1) / (k + θ) with hα
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hkθ]; nlinarith
  refine ⟨α, hα0, hα1, ?_⟩
  set t := sched k α with ht
  have ht0 : t 0 = 0 := sched_zero k α
  have hts : StrictMono t := sched_strictMono hα0 hα1 hk
  have hL : (k + 1 - α) = (k + 1) * k / (k + θ) := by rw [hα]; field_simp; ring
  have hLpos : 0 < k + 1 - α := by rw [hL]; positivity
  -- index of the cycle containing `n - 1`
  set idx : ℕ → ℕ := fun n => lastIdx t (n - 1) with hidx
  have hspec : ∀ n, 1 ≤ n → t (idx n) < n ∧ n ≤ t (idx n + 1) := by
    intro n hn
    have h1 := lastIdx_spec ht0 (n - 1)
    refine ⟨by simp only [hidx]; omega, ?_⟩
    by_contra hcon
    push_neg at hcon
    have h2 : idx n + 1 ≤ lastIdx t (n - 1) :=
      Nat.le_findGreatest ((hts.id_le _).trans (by simp only [id]; omega)) (by omega)
    simp only [hidx] at h2; omega
  have hidxt : Tendsto idx atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (t (m + 1) + 1)] with n hn
    by_contra hcon
    push_neg at hcon
    have h2 := (hspec n (by omega)).2
    have : t (idx n + 1) ≤ t (m + 1) := hts.monotone (by omega)
    omega
  have hts_real : ∀ m : ℕ, (t m : ℝ) = (k + 1) * m - fl α m := by
    intro m
    have : ((t m + fl α m : ℕ) : ℝ) = ((k + 1) * m : ℕ) := by rw [ht, sched_add hα0 hα1]
    push_cast at this; linarith
  have hfl := tendsto_fl hα0
  have htm : Tendsto (fun m : ℕ => (t m : ℝ) / m) atTop (𝓝 (k + 1 - α)) := by
    refine (hfl.const_sub ((k : ℝ) + 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    rw [hts_real]; field_simp
  have hzero : ∀ c : ℝ, Tendsto (fun m : ℕ => c / (m : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_div_atTop_nhds_zero_nat c
  -- general ratio limit
  have hratio : ∀ (G0 G1 c : ℝ), Tendsto (fun m : ℕ =>
      (c + fl α m * G0 + (m - fl α m) * G1) / t m) atTop
      (𝓝 ((α * G0 + (1 - α) * G1) / (k + 1 - α))) := by
    intro G0 G1 c
    have h := (((hzero c).add (hfl.mul_const G0)).add
      ((hfl.const_sub 1).mul_const G1)).div htm hLpos.ne'
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [Pi.div_apply]
    have ht0' : (0 : ℝ) < t m := by
      have : t 0 < t m := hts (by omega)
      exact_mod_cast (by omega : 0 < t m)
    field_simp
  have hcyc : ∀ j, 0 ≤ cycErr p j := fun j => Finset.sum_nonneg fun i _ => pk_nonneg hp.le hp2.le i
  have hbe : ∀ j, 0 ≤ binEntropy (pk p j) := fun j => binEntropy_nonneg (pk_nonneg hp.le hp2.le j)
    ((pk_le hp.le hp2.le j).trans (by norm_num))
  have hfm : ∀ m : ℕ, (fl α m : ℝ) ≤ m := fun m => by exact_mod_cast fl_le hα0 hα1 m
  constructor
  · -- distortion
    unfold avgDist
    have hlim := hratio (cycErr p k) (cycErr p (k + 1)) (cycErr p k + cycErr p (k + 1))
    refine (limsup_le_of_index hidxt hlim ?_).trans (le_of_eq ?_)
    · filter_upwards [hidxt.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn1 hn
      obtain ⟨h2, h3⟩ := hspec n hn
      set m := idx n
      have htpos : 0 < t m := by have : t 0 < t m := hts (by omega); omega
      have e1 : ∑ j ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal
          (hamming (X j ω) ((holdCoder t ht0).out X j ω)) ∂μ
          ≤ ENNReal.ofReal (cycErr p k + cycErr p (k + 1) + fl α m * cycErr p k
            + (m - fl α m) * cycErr p (k + 1)) := by
        refine (Finset.sum_le_sum_of_subset (Finset.range_mono h3)).trans ?_
        rw [hold_dist_sum ht0 hts hX, sum_gap hα0 hα1 k hcyc]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases fl_step hα0 hα1 m with h | h <;> rw [h] <;> push_cast <;>
          nlinarith [hcyc k, hcyc (k + 1)]
      calc _ ≤ ENNReal.ofReal (cycErr p k + cycErr p (k + 1) + fl α m * cycErr p k
            + (m - fl α m) * cycErr p (k + 1)) / (t m : ℝ≥0∞) := by
            refine ENNReal.div_le_div e1 ?_
            exact_mod_cast h2.le
        _ = _ := by
            rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast htpos), ENNReal.ofReal_natCast]
    · congr 1
      rw [cycErr_eq hp, cycErr_eq hp, hL, hα]
      push_cast
      field_simp
      ring
  · -- rate
    unfold rateBits
    have hl2 : 0 < log 2 := log_pos one_lt_two
    have hlim := hratio (binEntropy (pk p k) / log 2) (binEntropy (pk p (k + 1)) / log 2) 1
    refine (limsup_le_of_index hidxt hlim ?_).trans (le_of_eq ?_)
    · filter_upwards [hidxt.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn1 hn
      obtain ⟨h2, h3⟩ := hspec n hn
      set m := idx n
      have htpos : 0 < t m := by have : t 0 < t m := hts (by omega); omega
      have hnn : 0 ≤ (fl α m : ℝ) * binEntropy (pk p k) + (m - fl α m) * binEntropy (pk p (k + 1)) :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hbe _))
          (mul_nonneg (by linarith [hfm m]) (hbe _))
      have e1 : discEntropy μ (hist ((holdCoder t ht0).out X) n)
          ≤ ENNReal.ofReal (log 2 + (fl α m * binEntropy (pk p k)
            + (m - fl α m) * binEntropy (pk p (k + 1)))) := by
        refine (hold_entropy_block ht0 hts hX h2 h3).trans ?_
        refine (hold_entropy_reveal ht0 hts hX m).trans ?_
        rw [sum_gap hα0 hα1 k (G := fun j => binEntropy (pk p j)) hbe,
          ENNReal.ofReal_add hl2.le hnn]
      calc _ ≤ ENNReal.ofReal (log 2 + (fl α m * binEntropy (pk p k)
            + (m - fl α m) * binEntropy (pk p (k + 1)))) / ENNReal.ofReal (log 2)
              / (t m : ℝ≥0∞) := by
            refine ENNReal.div_le_div (ENNReal.div_le_div_right e1 _) ?_
            exact_mod_cast h2.le
        _ = _ := by
            rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast htpos), ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_div_of_pos hl2]
            congr 3
            field_simp
            ring
    · congr 1
      unfold cornerR
      rw [hL, hα]
      push_cast
      field_simp
      ring

end InfoTheory.PaperProofs.CausalRdGaussMarkov

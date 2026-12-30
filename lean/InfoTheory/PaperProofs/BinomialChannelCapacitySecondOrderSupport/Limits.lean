import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Mass
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Cutoff

/-! # Endpoint limits of measures of bounded cost, and the lower bound of Theorem 2 -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Change of variables `x = np` -/

lemma integral_imL {n : ℕ} (hn : 1 ≤ n) (ν : Measure ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(imL n ν) = ∫ p, f (n * p) ∂ν := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact (Homeomorph.mulLeft₀ (n : ℝ) hn0).measurableEmbedding.integral_map f

lemma integral_imL_div {n : ℕ} (hn : 1 ≤ n) (ν : Measure ℝ) (f : ℝ → ℝ) :
    ∫ x, f (x / n) ∂(imL n ν) = ∫ p, f p ∂ν := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [integral_imL hn]
  congr 1; ext p; rw [mul_div_cancel_left₀ _ hn0]

lemma imL_ae {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) : ∀ᵐ x ∂(imL n ν), x ∈ Icc (0 : ℝ) n := by
  have h1 : ∀ᵐ x ∂(imL n ν), 0 ≤ x := by
    rw [ae_iff]; convert imL_neg (n := n) h using 2; ext x; simp
  have h2 : ∀ᵐ x : ℝ ∂(imL n ν), x ≤ (n : ℝ) := by
    rw [ae_iff]; convert imL_far (n := n) h using 2; ext x; simp
  filter_upwards [h1, h2] with x a b using ⟨a, b⟩

lemma aesm_imL {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (n : ℝ))) : AEStronglyMeasurable f (imL n ν) := by
  have : (imL n ν).restrict (Icc 0 (n : ℝ)) = imL n ν := Measure.restrict_eq_self_of_ae_mem (imL_ae h)
  rw [← this]; exact hf.aestronglyMeasurable measurableSet_Icc

lemma continuousOn_RL_scaled {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun x : ℝ => RL n (x / n)) (Icc 0 (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (continuousOn_RL n hn).comp (by fun_prop) fun x hx => ?_
  exact ⟨div_nonneg hx.1 hn0.le, (div_le_one hn0).2 hx.2⟩

lemma continuous_binW_scaled (n s : ℕ) : Continuous fun x : ℝ => binW n (x / n) s :=
  (continuous_binW n s).comp (by fun_prop)

/-! ### Sequences of bounded cost -/

/-- A sequence of inputs with cost at most `2`. -/
def Cheap (ν : ℕ → Measure ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → IsInput (ν n) ∧ Fn n (ν n) ≤ 2

lemma Cheap.refl {ν : ℕ → Measure ℝ} (h : Cheap ν) : Cheap fun n =>
    InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.refl (ν n) := fun n hn =>
  ⟨isInput_refl (h n hn).1, by rw [Fn_refl]; exact (h n hn).2⟩

lemma Cheap.WB {ν : ℕ → Measure ℝ} (h : Cheap ν) {l : Filter ℕ} (hl : l ≤ atTop) :
    ∀ᶠ n in l, WB D0 (imL n (ν n)) :=
  hl ((eventually_ge_atTop 1).mono fun n hn => WB_imL hn (h n hn).1 (h n hn).2)

lemma Cheap.far {ν : ℕ → Measure ℝ} (h : Cheap ν) {l : Filter ℕ} (hl : l ≤ atTop) :
    ∀ᶠ n in l, imL n (ν n) (Ioi (n : ℝ)) = 0 :=
  hl ((eventually_ge_atTop 1).mono fun n hn => imL_far (h n hn).1)

/-- Vague limits exist along ultrafilters and lie in `𝓜`. -/
theorem Cheap.exists_limit {ν : ℕ → Measure ℝ} (h : Cheap ν) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ σ : Measure ℝ, MemM σ ∧ VagueTendsto (fun n => imL n (ν n)) l σ := by
  obtain ⟨σ, hfin, hwb, hv⟩ := exists_vague_limit l D0_ne_top (h.WB hl)
  refine ⟨σ, ⟨hwb.1, 3 * 22000, fun j => ?_⟩, hv⟩
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine vague_JJ_le D0_ne_top hfin (h.WB hl) hv (fun j => hl ?_) j
  exact eventually_JJ_le ((eventually_ge_atTop 1).mono h) j

lemma Cheap.WB_limit {ν : ℕ → Measure ℝ} (h : Cheap ν) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {σ : Measure ℝ} (hσ : MemM σ) (hv : VagueTendsto (fun n => imL n (ν n)) l σ) :
    InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.WB D0 σ :=
  WB.limit D0_ne_top hσ.finite (h.WB hl) hv

/-- Lemma 5(iii): fixed output coordinates converge. -/
theorem Cheap.tendsto_out {ν : ℕ → Measure ℝ} (h : Cheap ν) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {σ : Measure ℝ} (hσ : MemM σ)
    (hv : VagueTendsto (fun n => imL n (ν n)) l σ) (s : ℕ) :
    Tendsto (fun n => out n (ν n) s) l (𝓝 (Kop σ s)) := by
  have h1 := vague_UC hl D0_ne_top (h.WB_limit hl hσ hv) (h.WB hl) (h.far hl) hv
    (A := 2 ^ s) (by positivity) (continuous_kk s).continuousOn
    (fun x hx => by rw [abs_of_nonneg (kk_nonneg s hx)]; exact kk_tail s hx) (UC_binW s)
    (Eventually.of_forall fun n => (continuous_binW_scaled n s).aestronglyMeasurable)
  refine h1.congr' (hl ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact integral_imL_div hn (ν n) fun p => binW n p s

/-- Lemma 5(iii): the penalty converges. -/
theorem Cheap.tendsto_RL {ν : ℕ → Measure ℝ} (h : Cheap ν) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {σ : Measure ℝ} (hσ : MemM σ)
    (hv : VagueTendsto (fun n => imL n (ν n)) l σ) :
    Tendsto (fun n => ∫ p, RL n p ∂(ν n)) l (𝓝 (∫ x, rr x ∂σ)) := by
  have h1 := vague_UC hl D0_ne_top (h.WB_limit hl hσ hv) (h.WB hl) (h.far hl) hv
    (A := 1) zero_le_one continuousOn_rr
    (fun x hx => by
      rw [abs_of_nonneg (rr_nonneg hx)]; exact (rr_lt_exp hx).le.trans (exp_neg_le_half hx)) UC_RL
    (hl ((eventually_ge_atTop 1).mono fun n hn => aesm_imL (h n hn).1 (continuousOn_RL_scaled hn)))
  refine h1.congr' (hl ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact integral_imL_div hn (ν n) fun p => RL n p

lemma MemM.integrable_rr {σ : Measure ℝ} (h : MemM σ) : Integrable rr σ := by
  obtain ⟨D, hD, hw⟩ := h.exists_WB
  refine hw.integrable hD (A := 1) ?_ ?_
  · have : σ.restrict (Ici 0) = σ := Measure.restrict_eq_self_of_ae_mem h.ae_nonneg
    rw [← this]; exact continuousOn_rr.aestronglyMeasurable measurableSet_Ici
  · filter_upwards [h.ae_nonneg] with x hx
    rw [abs_of_nonneg (rr_nonneg hx), one_mul]
    refine (rr_lt_exp hx).le.trans ?_
    rw [Real.exp_le_exp]; linarith

lemma MemM.lintegral_rr {σ : Measure ℝ} (h : MemM σ) :
    ∫⁻ x, ENNReal.ofReal (rr x) ∂σ = ENNReal.ofReal (∫ x, rr x ∂σ) :=
  (ofReal_integral_eq_lintegral_ofReal h.integrable_rr
    (h.ae_nonneg.mono fun _ hx => rr_nonneg hx)).symm

lemma MemM.integral_rr_nonneg {σ : Measure ℝ} (h : MemM σ) : 0 ≤ ∫ x, rr x ∂σ :=
  integral_nonneg_of_ae (h.ae_nonneg.mono fun _ hx => rr_nonneg hx)

lemma MemM.Hent_nonneg {σ : Measure ℝ} (h : MemM σ) (s : ℕ) : 0 ≤ Hent (Kop σ s) (dd s) :=
  InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.Hent_nonneg
    (Kop_nonneg h.ae_nonneg s) (dd_pos s)

/-- `F(σ) < ∞` iff the output series converges. -/
lemma MemM.FF_ne_top_iff {σ : Measure ℝ} (h : MemM σ) :
    FF σ ≠ ⊤ ↔ Summable fun s : ℕ => Hent (Kop σ s) (dd s) := by
  unfold FF
  rw [h.lintegral_rr, ENNReal.add_ne_top]
  constructor
  · rintro ⟨h1, _⟩
    exact (ENNReal.summable_toReal h1).congr fun s => ENNReal.toReal_ofReal (h.Hent_nonneg s)
  · intro hs
    refine ⟨?_, ENNReal.ofReal_ne_top⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg h.Hent_nonneg hs]; exact ENNReal.ofReal_ne_top

lemma MemM.FF_eq {σ : Measure ℝ} (h : MemM σ) (hF : FF σ ≠ ⊤) :
    FF σ = ENNReal.ofReal (∑' s : ℕ, Hent (Kop σ s) (dd s) + ∫ x, rr x ∂σ) := by
  have hs := h.FF_ne_top_iff.1 hF
  unfold FF
  rw [h.lintegral_rr, ← ENNReal.ofReal_tsum_of_nonneg h.Hent_nonneg hs,
    ← ENNReal.ofReal_add (tsum_nonneg h.Hent_nonneg) h.integral_rr_nonneg]

lemma MemM.FF_toReal {σ : Measure ℝ} (h : MemM σ) (hF : FF σ ≠ ⊤) :
    (FF σ).toReal = ∑' s : ℕ, Hent (Kop σ s) (dd s) + ∫ x, rr x ∂σ := by
  rw [h.FF_eq hF]
  exact ENNReal.toReal_ofReal (add_nonneg (tsum_nonneg h.Hent_nonneg) h.integral_rr_nonneg)

/-! ### Continuity of `H` in both arguments -/

lemma tendsto_Hent {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {A B : ℝ} (hB : 0 < B)
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    Tendsto (fun i => Hent (a i) (b i)) l (𝓝 (Hent A B)) := by
  have e : ∀ x y : ℝ, y ≠ 0 → Hent x y = x * Real.log x - x * Real.log y - x + y := by
    intro x y hy
    unfold Hent
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.log_div hx hy]; ring
  rw [e A B hB.ne']
  have h1 := (Real.continuous_mul_log.tendsto A).comp ha
  have h2 := ha.mul (hb.log hB.ne')
  refine (((h1.sub h2).sub ha).add hb).congr' ?_
  filter_upwards [hb.eventually (lt_mem_nhds hB)] with i hi
  exact (e _ _ hi.ne').symm

/-! ### The lower bound -/

lemma sum_two_ends_le {n S : ℕ} (h : 2 * S ≤ n) {f : ℕ → ℝ} (hf : ∀ s ≤ n, 0 ≤ f s) :
    ∑ s ∈ Finset.range S, f s + ∑ s ∈ Finset.range S, f (n - s) ≤
      ∑ s ∈ Finset.range (n + 1), f s := by
  have hinj : Set.InjOn (fun s => n - s) (Finset.range S : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < S := by simpa using ha
    have hb' : b < S := by simpa using hb
    simp only at hab; omega
  rw [← Finset.sum_image (f := f) hinj, ← Finset.sum_union]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ => hf s (mem_range_succ'.1 hs)
    intro s hs
    rw [Finset.mem_union, Finset.mem_image] at hs
    rw [Finset.mem_range]
    rcases hs with hs | ⟨t, ht, rfl⟩
    · have := Finset.mem_range.1 hs; omega
    · omega
  · rw [Finset.disjoint_left]
    intro s hs hs2
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.1 hs2
    have := Finset.mem_range.1 hs
    have := Finset.mem_range.1 ht
    omega

lemma integral_RR_eq {n : ℕ} (hn : 1 ≤ n) {ν : Measure ℝ} (h : IsInput ν) :
    ∫ p, RR n p ∂ν = ∫ p, RL n p ∂ν +
      ∫ p, RL n p ∂(InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.refl ν) := by
  rw [integral_refl, ← integral_add (h.integrable (continuousOn_RL n hn))]
  · rfl
  · refine h.integrable ((continuousOn_RL n hn).comp (by fun_prop) fun p hp => ?_)
    exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- Lower bound: if both endpoint images converge along `l` and `F_n(ν_n) ≤ c` eventually, then
`F(σ_L) + F(σ_R) ≤ c`. -/
theorem Cheap.lower {ν : ℕ → Measure ℝ} (h : Cheap ν) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {σL σR : Measure ℝ} (hL : MemM σL) (hR : MemM σR)
    (hvL : VagueTendsto (fun n => imL n (ν n)) l σL)
    (hvR : VagueTendsto (fun n => imR n (ν n)) l σR) {c : ℝ} (hc : ∀ᶠ n in l, Fn n (ν n) ≤ c) :
    FF σL + FF σR ≤ ENNReal.ofReal c := by
  have h' := h.refl
  have hvR' : VagueTendsto (fun n => imL n
      (InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.refl (ν n))) l σR := by
    simpa only [← imR_eq] using hvR
  have hfin : ∀ S : ℕ, ∑ s ∈ Finset.range S, Hent (Kop σL s) (dd s) +
      ∑ s ∈ Finset.range S, Hent (Kop σR s) (dd s) + (∫ x, rr x ∂σL + ∫ x, rr x ∂σR) ≤ c := by
    intro S
    have t1 : Tendsto (fun n => ∑ s ∈ Finset.range S, Hent (out n (ν n) s) (vv n s)) l
        (𝓝 (∑ s ∈ Finset.range S, Hent (Kop σL s) (dd s))) :=
      tendsto_finsetSum _ fun s _ =>
        tendsto_Hent (dd_pos s) (h.tendsto_out hl hL hvL s) ((tendsto_vv s).mono_left hl)
    have t2 : Tendsto (fun n => ∑ s ∈ Finset.range S, Hent (out n (ν n) (n - s)) (vv n (n - s))) l
        (𝓝 (∑ s ∈ Finset.range S, Hent (Kop σR s) (dd s))) := by
      refine tendsto_finsetSum _ fun s _ =>
        tendsto_Hent (dd_pos s) ?_ ((tendsto_vv_right s).mono_left hl)
      refine (h'.tendsto_out hl hR hvR' s).congr' (hl ((eventually_ge_atTop s).mono fun n hn => ?_))
      exact out_refl n (ν n) hn
    have t3 := (h.tendsto_RL hl hL hvL).add (h'.tendsto_RL hl hR hvR')
    refine le_of_tendsto ((t1.add t2).add t3) ?_
    filter_upwards [hc, hl (eventually_ge_atTop 1), hl (eventually_ge_atTop (2 * S))] with n h1 h2 h3
    refine le_trans ?_ h1
    have hi := (h n h2).1
    unfold Fn
    rw [integral_RR_eq h2 hi]
    refine add_le_add (sum_two_ends_le h3 (f := fun s => Hent (out n (ν n) s) (vv n s))
      fun s hs => ?_) le_rfl
    exact Hent_nonneg (out_nonneg hi n s) (vv_pos hs)
  have e : FF σL + FF σR = ∑' s : ℕ, (ENNReal.ofReal (Hent (Kop σL s) (dd s)) +
      ENNReal.ofReal (Hent (Kop σR s) (dd s))) + (∫⁻ x, ENNReal.ofReal (rr x) ∂σL +
        ∫⁻ x, ENNReal.ofReal (rr x) ∂σR) := by
    unfold FF; rw [ENNReal.tsum_add]; abel
  rw [e]
  refine le_of_tendsto' ((ENNReal.tendsto_nat_tsum _).add_const _) fun S => ?_
  rw [hL.lintegral_rr, hR.lintegral_rr, ← ENNReal.ofReal_add hL.integral_rr_nonneg
    hR.integral_rr_nonneg, Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg fun s _ => hL.Hent_nonneg s,
    ← ENNReal.ofReal_sum_of_nonneg fun s _ => hR.Hent_nonneg s,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun s _ => hL.Hent_nonneg s)
      (Finset.sum_nonneg fun s _ => hR.Hent_nonneg s),
    ← ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun s _ => hL.Hent_nonneg s)
      (Finset.sum_nonneg fun s _ => hR.Hent_nonneg s))
      (add_nonneg hL.integral_rr_nonneg hR.integral_rr_nonneg)]
  exact ENNReal.ofReal_le_ofReal (hfin S)

/-! ### The endpoint limit `ρ` of the reference -/

lemma VagueTendsto.of_ultrafilter {μ : ℕ → Measure ℝ} {σ : Measure ℝ}
    (h : ∀ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop → VagueTendsto μ l σ) :
    VagueTendsto μ atTop σ := fun f hf hs =>
  tendsto_iff_ultrafilter _ _ _ |>.2 fun l hl => h l hl f hf hs

/-- Both endpoint images of the reference measures converge to a measure `ρ ∈ 𝓜` with `Kρ = d`. -/
theorem exists_rho {ν : ℕ → Measure ℝ} (h : Cheap ν)
    (hv : ∀ n : ℕ, 1 ≤ n → ∀ s ≤ n, out n (ν n) s = vv n s) :
    ∃ ρ : Measure ℝ, MemM ρ ∧ (∀ s, Kop ρ s = dd s) ∧
      VagueTendsto (fun n => imL n (ν n)) atTop ρ ∧ VagueTendsto (fun n => imR n (ν n)) atTop ρ := by
  have key : ∀ ν : ℕ → Measure ℝ, Cheap ν → (∀ n : ℕ, 1 ≤ n → ∀ s ≤ n, out n (ν n) s = vv n s) →
      ∀ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop → ∃ σ, MemM σ ∧ (∀ s, Kop σ s = dd s) ∧
        VagueTendsto (fun n => imL n (ν n)) l σ := by
    intro ν h hv l hl
    obtain ⟨σ, hσ, hvσ⟩ := h.exists_limit l hl
    refine ⟨σ, hσ, fun s => ?_, hvσ⟩
    refine tendsto_nhds_unique (h.tendsto_out hl hσ hvσ s) (((tendsto_vv s).mono_left hl).congr' ?_)
    exact hl ((eventually_ge_atTop (max 1 s)).mono fun n hn =>
      (hv n (le_of_max_le_left hn) s (le_of_max_le_right hn)).symm)
  have hv' : ∀ n : ℕ, 1 ≤ n → ∀ s ≤ n,
      out n (InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder.refl (ν n)) s = vv n s :=
    fun n hn s hs => by rw [out_refl n _ hs, hv n hn _ (Nat.sub_le _ _), vv_symm hs]
  obtain ⟨ρ, hρ, hKρ, _⟩ := key ν h hv (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  have huniq : ∀ ν : ℕ → Measure ℝ, Cheap ν →
      (∀ n : ℕ, 1 ≤ n → ∀ s ≤ n, out n (ν n) s = vv n s) →
      VagueTendsto (fun n => imL n (ν n)) atTop ρ := fun ν h hv =>
    VagueTendsto.of_ultrafilter fun l hl => by
      obtain ⟨σ, hσ, hK, hvσ⟩ := key ν h hv l hl
      rwa [Kop_injective_MemM hσ hρ fun s => by rw [hK, hKρ]] at hvσ
  refine ⟨ρ, hρ, hKρ, huniq ν h hv, ?_⟩
  simpa only [← imR_eq] using huniq _ h.refl hv'

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

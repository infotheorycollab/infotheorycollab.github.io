import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.HighRateBoundary

/-! Burnashev, Problems of Information Transmission 51 (2015), §1, equations
(2), (4), (12)–(15). Rates in this module are measured in nats. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set Filter Topology
noncomputable section

def lpDistance (a t : ℝ) :=
  2 * (a * (1-a) - t * (1-t)) / (1 + 2 * sqrt (t * (1-t)))

def lpRate (w : ℝ × ℝ) := log 2 - binEntropy w.1 + binEntropy w.2

def lpLevel (p : ℝ) : Set (ℝ × ℝ) :=
  {w | 0 ≤ w.2 ∧ w.2 ≤ w.1 ∧ w.1 ≤ 1/2 ∧ lpDistance w.1 w.2 = shellDistance p}

/-- The optimized lower endpoint in Theorem 1(1), equation (14). -/
def burnashevRate (p : ℝ) := sInf (lpRate '' lpLevel p)

variable {p : ℝ}

theorem lpLevel_compact (p : ℝ) : IsCompact (lpLevel p) := by
  have hc : Continuous (fun w : ℝ × ℝ => lpDistance w.1 w.2) := by
    unfold lpDistance
    have hf : Continuous (fun w : ℝ × ℝ => 2*(w.1*(1-w.1)-w.2*(1-w.2))) := by fun_prop
    have hg : Continuous (fun w : ℝ × ℝ => 1 + 2*sqrt (w.2*(1-w.2))) := by fun_prop
    exact hf.div hg (fun w => (show 0 < 1 + 2*sqrt (w.2*(1-w.2)) by positivity).ne')
  have h : IsClosed (lpLevel p) :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_eq hc continuous_const)))
  apply (isCompact_Icc (a:=((0:ℝ), (0:ℝ))) (b:=((1:ℝ)/2,(1:ℝ)/2))).of_isClosed_subset h
  rintro w ⟨ht,hta,ha,_⟩
  exact ⟨⟨ht.trans hta,ht⟩,ha,hta.trans ha⟩

theorem lpLevel_critical (hp : 0 < p ∧ p < 1/2) : (criticalBias p,0) ∈ lpLevel p := by
  obtain ⟨hx,hx'⟩ := (critical_bias_slope hp).1
  refine ⟨le_rfl,hx.le,hx'.le,?_⟩
  simp only [lpDistance,zero_mul,sub_zero,sqrt_zero,mul_zero,add_zero,div_one]
  rw [(critical_parameters hp).2.2.1,mul_assoc]

theorem burnashev_minimum (hp : 0 < p ∧ p < 1/2) :
    ∃ w ∈ lpLevel p, lpRate w = burnashevRate p ∧ ∀ v ∈ lpLevel p, lpRate w ≤ lpRate v := by
  have hc : Continuous lpRate := by unfold lpRate; fun_prop
  obtain ⟨w,hw,hm⟩ := (lpLevel_compact p).exists_isMinOn ⟨_,lpLevel_critical hp⟩ hc.continuousOn
  refine ⟨w,hw,?_,fun _ hv => hm hv⟩
  have h : IsLeast (lpRate '' lpLevel p) (lpRate w) := by
    refine ⟨⟨w,hw,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm hv
  exact h.csInf_eq.symm

theorem burnashev_positive (hp : 0 < p ∧ p < 1/2) : 0 < burnashevRate p := by
  obtain ⟨⟨a,t⟩,⟨ht,hta,ha,hg⟩,he,_⟩ := burnashev_minimum hp
  change 0 ≤ t at ht
  change t ≤ a at hta
  change a ≤ 1/2 at ha
  change lpDistance a t = shellDistance p at hg
  rw [← he]
  change 0 < log 2 - binEntropy a + binEntropy t
  have hh : 0 ≤ log 2 - binEntropy a := sub_nonneg.mpr binEntropy_le_log_two
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [binEntropy_zero,add_zero]
    apply sub_pos.mpr
    rw [binEntropy_lt_log_two]
    intro he'
    have hh' := (random_parameters hp).2.1
    rw [← hg,he'] at hh'
    norm_num [lpDistance] at hh'
  exact add_pos_of_nonneg_of_pos hh (binEntropy_pos h (by linarith))

theorem entropy_square (s : ℝ) (hs : s^2 ≤ 1) :
    binEntropy (s^2) ≤ s*(2*negMulLog s+s) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, sq,negMulLog_mul]
  linarith only [negMulLog_le_one_sub_self (sub_nonneg.mpr (show s*s ≤ 1 by rwa [← sq]))]

/-- A small positive auxiliary parameter improves on τ=0. Its entropy cost
is of smaller order than the square-root gain in the sphere radius. -/
theorem burnashev_subcritical (hp : 0 < p ∧ p < 1/2) :
    burnashevRate p < criticalRate p := by
  let x := criticalBias p
  let d := shellDistance p
  have hx : 0 < x ∧ x < 1/2 := (critical_bias_slope hp).1
  have hd : 0 < d ∧ d < 1/2 := ⟨(random_parameters hp).1,(random_parameters hp).2.1⟩
  have hx' : d = 2*x*(1-x) := (critical_parameters hp).2.2.1
  let F := fun s : ℝ => d/2*(1+2*sqrt (s^2*(1-s^2)))+s^2*(1-s^2)
  have hc : 0 < criticalRate p := gv_positive hx
  have hF : Continuous F := by unfold F; fun_prop
  have hl : ∀ᶠ s : ℝ in 𝓝[>] 0, F s < 1/4 :=
    (hF.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.eventually
      (gt_mem_nhds (by simp [F]; linarith [hd.2]))
  have ht : Continuous (fun s => 2*negMulLog s+s) := by fun_prop
  have hr : ∀ᶠ s : ℝ in 𝓝[>] 0, 2*negMulLog s+s < d * criticalRate p :=
    (ht.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.eventually
      (gt_mem_nhds (by simpa using mul_pos hd.1 hc))
  have hw : ∀ᶠ s : ℝ in 𝓝[>] 0, s < min x (1/2) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min hx.1 (by norm_num)))
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and (hl.and (hr.and hw))).exists
  have hs' : 0 < s := hs
  have hs₀ : s^2 ≤ x := by nlinarith [(lt_min_iff.mp h₃).1,(lt_min_iff.mp h₃).2]
  have hs₁ : s/2 ≤ sqrt (s^2*(1-s^2)) := by
    apply le_sqrt_of_sq_le
    have h : 1/4 ≤ 1-s^2 := by linarith [hx.2]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg s)]
  let a := (1-s*d)*x+s*d*(1/2)
  have hd₀ := hd.1
  have hw₁ : 0 ≤ 1-s*d := by nlinarith [hd.2,(lt_min_iff.mp h₃).2]
  have ha : x ≤ a := by unfold a; nlinarith [mul_nonneg (mul_pos hs' hd.1).le (sub_nonneg.mpr hx.2.le)]
  have hb : a ≤ 1/2 := by unfold a; nlinarith [mul_nonneg hw₁ (sub_nonneg.mpr hx.2.le)]
  have hg : a*(1-a) ≤ F s := by
    have he : a-x ≤ s*d/2 := by unfold a; nlinarith [mul_nonneg (mul_pos hs' hd.1).le hx.1.le]
    have hh : x^2 ≤ a^2 := pow_le_pow_left₀ hx.1.le ha 2
    unfold F
    linarith only [he,hh,hx',mul_le_mul_of_nonneg_left hs₁ hd.1.le,
      mul_nonneg (sq_nonneg s) (show 0 ≤ 1-s^2 by linarith [hx.2])]
  obtain ⟨b,hb',he⟩ := intermediate_value_Icc hb
    (show Continuous (fun v : ℝ => v*(1-v)) by fun_prop).continuousOn
    (show F s ∈ Icc (a*(1-a)) (1/2*(1-1/2)) from ⟨hg,by linarith⟩)
  have hm : (b,s^2) ∈ lpLevel p := by
    refine ⟨sq_nonneg _,hs₀.trans (ha.trans hb'.1),hb'.2,?_⟩
    change lpDistance b (s^2) = d
    unfold lpDistance
    apply (div_eq_iff (by positivity)).mpr
    change b*(1-b) = F s at he
    rw [he]
    unfold F
    ring
  have hf := strictConcave_binEntropy.concaveOn.2
    (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1.le,by linarith [hx.2]⟩)
    (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 by norm_num) hw₁ (mul_pos hs' hd.1).le (by ring)
  simp only [smul_eq_mul] at hf
  change (1-s*d)*binEntropy x+s*d*binEntropy (1/2) ≤ binEntropy a at hf
  rw [one_div,binEntropy_two_inv] at hf
  have hj : binEntropy a ≤ binEntropy b := binEntropy_strictMonoOn.monotoneOn
    ⟨hx.1.le.trans ha,by simpa only [one_div] using hb⟩
    ⟨(hx.1.le.trans ha).trans hb'.1,by simpa only [one_div] using hb'.2⟩ hb'.1
  obtain ⟨w,_,he',hm'⟩ := burnashev_minimum hp
  rw [← he']
  refine (hm' _ hm).trans_lt ?_
  change log 2 - binEntropy b + binEntropy (s^2) < log 2 - binEntropy x
  have hc' : 2*negMulLog s+s < d*(log 2-binEntropy x) := h₂
  linarith only [hf,hj,entropy_square s (by linarith [hx.2]),mul_lt_mul_of_pos_left hc' hs']

end
open Lean Elab Command in
run_cmd do
  for result in #[``lpLevel_compact,``lpLevel_critical,``burnashev_minimum,
      ``burnashev_positive,``burnashev_subcritical,``entropy_square] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

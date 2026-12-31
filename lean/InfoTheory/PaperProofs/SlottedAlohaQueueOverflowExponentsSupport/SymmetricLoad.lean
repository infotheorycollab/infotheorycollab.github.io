import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.SmallLoads

/-! Identify the actual symmetric stationary capacity with the optimal
moment test, and transfer the quadratic remainder to the QoS variable. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Small
open Real Set Filter Topology Slot Asymptotics

def sym (d : ℝ) := sSup {a : ℝ | (a,a) ∈ Ceff d}

lemma identification {d : ℝ} (hd : 0 < d) : sym d = sSup (rates (exp d)) := by
  let A := rates (exp d)
  have hA : {a : ℝ | (a,a) ∈ Ceff d} = insert 0 A := by
    ext a
    have aux (ha : a ∈ Ioo (0:ℝ) 1) : (a,a) ∈ Ceff d ↔ ∃ p q, OK (exp d) a a p q := by
      rw [attained ha ha hd]
      simp only [supports_iff (one_lt_exp_iff.mpr hd) ha ha]
    constructor
    · intro h
      change (a,a) ∈ Ceff d at h
      have ha : a ∈ Ico (0:ℝ) 1 := h.1
      rcases ha.1.eq_or_lt with he|he
      · exact Or.inl he.symm
      exact Or.inr ⟨⟨he,ha.2⟩,(aux ⟨he,ha.2⟩).mp h⟩
    rintro (he|ha)
    · subst a
      have h₀ : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
      exact ⟨h₀,h₀,fun c _ => ⟨_,_,left_axis h₀ c⟩⟩
    exact (aux ha.1).mpr ha.2
  unfold sym
  rw [hA]
  rcases A.eq_empty_or_nonempty with he|he
  · change sSup (insert 0 A) = sSup A
    simp [he]
  obtain ⟨x,hx⟩ := he
  have hb : BddAbove A := ⟨1,fun _ h => h.1.2.le⟩
  rw [csSup_insert hb ⟨x,hx⟩]
  exact max_eq_right (hx.1.1.le.trans (le_csSup hb hx))

theorem high :
    (fun d => sym d / exp (-d) - (1-2*√2*exp (-(d/2)))) =O[atTop] (fun d => exp (-d)) ∧
    Tendsto (fun d => sym d / lamSymRtdma d) atTop (𝓝 1) := by
  obtain ⟨h₁,h₂⟩ := hierarchy
  constructor
  · obtain ⟨C,hC⟩ := isBigO_iff.mp h₁
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with d hh hd
    rw [identification hd]
    exact hh
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [identification hd]

lemma transfer {f : ℝ → ℝ} {a b K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), |f (1+t)-(a+b*t)| ≤ K*t^2) :
    (fun d => f (exp d)-(a+b*d)) =O[𝓝[>] 0] (fun d => d^2) := by
  have ht : Tendsto (fun d : ℝ => exp d-1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuous_exp.continuousAt (x:=0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).sub_const 1
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact sub_pos.mpr (one_lt_exp_iff.mpr hd)
  refine isBigO_iff.mpr ⟨4*K+|b|,?_⟩
  filter_upwards [ht.eventually h,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with d h₀ hd h₁
  change 0 < d at hd
  have he := Real.abs_exp_sub_one_sub_id_le (show |d| ≤ 1 by rw [abs_of_pos hd]; exact h₁.le)
  have hs : (exp d-1)^2 ≤ 4*d^2 := by
    have h₂ : exp d-1 ≤ 2*d := by nlinarith [(abs_le.mp he).2]
    nlinarith [sq_le_sq₀ (sub_nonneg.mpr (one_lt_exp_iff.mpr hd).le) (by positivity : 0 ≤ 2*d) |>.mpr h₂]
  rw [show 1+(exp d-1)=exp d by ring] at h₀
  simp only [norm_eq_abs,abs_of_nonneg (sq_nonneg d)]
  have hh := mul_le_mul_of_nonneg_left hs hk
  have hb := mul_le_mul_of_nonneg_left he (abs_nonneg b)
  rw [← abs_mul] at hb
  exact abs_le.mpr (by constructor <;> linarith only [hh,(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp h₀).1,(abs_le.mp h₀).2])

lemma slope : L = 5/(16*(1+2*√(3/7))) := by
  have he : √(3/7) = √21 / 7 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by norm_num),div_pow,sq_sqrt (by norm_num)]
    norm_num
  rw [he,eq_div_iff (by positivity)]
  unfold L
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]

theorem low :
    (fun d => sym d-(1/4-5/(16*(1+2*√(3/7)))*d)) =O[𝓝[>] 0] (fun d => d^2) := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, |sSup (rates (1+t))-(1/4+(-L)*t)| ≤ 1*t^2 := by
    filter_upwards [small] with t ht
    unfold load u at ht
    exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2])
  obtain ⟨C,hC⟩ := isBigO_iff.mp (transfer (f:=fun x => sSup (rates x)) zero_le_one h)
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin] with d hh hd
  rw [identification hd,← slope,sub_eq_add_neg (1/4:ℝ),← neg_mul]
  exact hh

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Small
end

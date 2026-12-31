import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Persistent

/-! Sharp threshold, including the endpoint limits and uniqueness of the
join between the two persistent-user arcs. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Real Set Filter Topology
variable {a b E : ℝ}

def satB (E a : ℝ) := x1SatClosed (arc2Ustar a E) E

lemma u_mono (h : 1 < E) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hab : a < b) : arc2Ustar a E < arc2Ustar b E := by
  have he := zero_lt_one.trans h
  have h₁ : 0 < 2*E-1-(E-1)*a := by nlinarith [ha.2]
  have h₂ : 0 < 2*E-1-(E-1)*b := by nlinarith [hb.2]
  unfold arc2Ustar
  apply sqrt_lt_sqrt (div_pos (mul_pos he ha.1) h₁).le
  rw [div_lt_div_iff₀ h₁ h₂]
  linarith only [mul_pos (mul_pos he (show 0 < 2*E-1 by linarith)) (sub_pos.mpr hab)]

theorem decreasing (h : 1 < E) : StrictAntiOn (satB E) (Ioo (0:ℝ) 1) :=
  fun _ ha _ hb hab => x1SatClosed_strictAnti h (thm6_arc2_amgm h ha.1 ha.2).1
    (u_mono h ha hb hab)

theorem ends (h : 1 < E) :
    Tendsto (satB E) (𝓝[>] 0) atTop ∧ Tendsto (satB E) (𝓝[<] 1) (𝓝 2) := by
  have hE := zero_lt_one.trans h
  have h₀ : 0 < 2*E-1 := by linarith
  have h₁ : 0 < E-1 := by linarith
  have hc (x : ℝ) (hx : x ≤ 1) : ContinuousAt (fun a => arc2Ustar a E) x := by
    have hd : 2*E-1-(E-1)*x ≠ 0 := by nlinarith
    unfold arc2Ustar;fun_prop (disch:=assumption)
  have he : arc2Ustar 1 E = 1 := by
    unfold arc2Ustar
    rw [show 2*E-1-(E-1)*1=E by ring,mul_one,div_self hE.ne',sqrt_one]
  constructor
  · have ht : Tendsto (fun a => arc2Ustar a E) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hh := (hc 0 zero_le_one).tendsto.mono_left
          (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
        rw [show arc2Ustar 0 E = 0 by simp [arc2Ustar]] at hh
        exact hh
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds zero_lt_one)] with a ha ha'
      exact (thm6_arc2_amgm h ha ha').1
    refine tendsto_atTop_mono (fun a => ?_) (tendsto_inv_nhdsGT_zero.comp ht)
    change (arc2Ustar a E)⁻¹ ≤ x1SatClosed _ _
    unfold x1SatClosed
    exact (le_add_of_nonneg_left (div_pos hE h₀).le).trans
      (le_add_of_nonneg_right (div_nonneg h₁.le (mul_nonneg h₀.le (sq_nonneg _))))
  have hsat : ContinuousAt (satB E) 1 := by
    have hu : arc2Ustar 1 E ≠ 0 := by rw [he];norm_num
    have hu' : (2*E-1)*arc2Ustar 1 E^2 ≠ 0 := by rw [he];positivity
    have hcont := hc 1 le_rfl
    unfold satB x1SatClosed
    fun_prop (disch:=assumption)
  have he' : satB E 1 = 2 := by
    unfold satB x1SatClosed
    rw [he,inv_one,one_pow,mul_one,add_right_comm,← add_div,show E+(E-1)=2*E-1 by ring,
      div_self h₀.ne']
    norm_num
  rw [← he']
  exact hsat.tendsto.mono_left nhdsWithin_le_nhds

lemma join_eq (h : 2 < E) : satB E (lam1Join E) = E := by
  obtain ⟨hv,_,_,he,_⟩ := joinRootV_props h
  have hv₀ := zero_lt_one.trans hv
  have h₀ : 0 < E := by linarith
  have h₁ : 0 < 2*E-1 := by linarith
  have h₂ : 0 < E*(joinRootV E)^2+E-1 := by nlinarith [mul_pos h₀ (sq_pos_of_pos hv₀)]
  have hid : arc2Ustar (lam1Join E) E = (joinRootV E)⁻¹ := by
    have h₃ : 0 < 2*E-1-(E-1)*((2*E-1)/(E*joinRootV E^2+E-1)) := by
      have hl := (joinRootV_props h).2.2.2.2.2
      unfold lam1Join at hl
      nlinarith
    unfold arc2Ustar lam1Join
    rw [show E*((2*E-1)/(E*joinRootV E^2+E-1))/
        (2*E-1-(E-1)*((2*E-1)/(E*joinRootV E^2+E-1))) = ((joinRootV E)⁻¹)^2 by
      rw [div_eq_iff h₃.ne',inv_pow,← div_eq_inv_mul,eq_div_iff (sq_pos_of_pos hv₀).ne']
      linear_combination div_mul_cancel₀ (2*E-1) h₂.ne',sqrt_sq (by positivity)]
  exact (congrArg (fun u => x1SatClosed u E) hid).trans he

theorem threshold (h : 2 < E) (ha : a ∈ Ioo (0:ℝ) 1) :
    (satB E a = E ↔ a = lam1Join E) ∧
    (E ≤ satB E a ↔ a ≤ lam1Join E) ∧
    (∀ v : ℝ, 0 < v → (E-1)*v^2+(2*E-1)*v-2*E*(E-1)=0 → v=joinRootV E) := by
  obtain ⟨hv,_,hq,_,hl,hu⟩ := joinRootV_props h
  have hm := decreasing (show 1 < E by linarith)
  have hj : lam1Join E ∈ Ioo (0:ℝ) 1 := ⟨hl,hu⟩
  refine ⟨⟨fun he => hm.injOn ha hj (he.trans (join_eq h).symm),fun he => he ▸ join_eq h⟩,?_,?_⟩
  · simpa only [join_eq h] using hm.le_iff_ge hj ha
  intro v hv' hh
  have hp : 0 < (E-1)*(v+joinRootV E)+(2*E-1) := by
    nlinarith [mul_pos (show 0 < E-1 by linarith) (show 0 < v+joinRootV E by linarith)]
  apply mul_left_cancel₀ hp.ne'
  linarith only [hq,hh]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end

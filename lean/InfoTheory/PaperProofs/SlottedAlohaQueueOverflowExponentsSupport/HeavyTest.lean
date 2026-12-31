import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Envelope

/-! Transfer the exact tangency-line comparison to all sufficiently high
loads. The zero of the quadratic test is included in the negative branch
of the feasibility criterion. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe
open Filter Topology Real Set

variable {m n w l b : ℝ}

lemma tangent_eval (h : Params n m l) (hb : b < 1) (hw : w*b < 1)
    (hg : good n m w b) (ht : T n m l (w*b) b = 0) :
    G n m l (w*b) b = H n m w b := by
  obtain ⟨he,hp,hx,hd⟩ := hg
  have heq : l*D n m w b = m*(1-b)^2 := by
    unfold T S at ht
    unfold D
    linarith
  have hb' := sub_pos.mpr hb
  have hf : M l b = X n m w b/D n m w b := by
    rw [eq_div_iff hd.ne']
    unfold M X
    field_simp
    have hh := heq; unfold D at hh
    unfold D
    linear_combination b*hh
  have ha : M l (w*b) = E n m w b/(P w b*D n m w b) := by
    rw [eq_div_iff (mul_pos hp hd).ne']
    have hwb := sub_pos.mpr hw
    unfold M P E J
    field_simp
    have hh := heq; unfold D at hh
    unfold D
    linear_combination w*b*hh
  have hs : S n m (w*b) b = X n m w b := by unfold S X; ring
  rw [G,hf,ha,hs,H,log_div hx.ne' hd.ne',log_div he.ne' (mul_pos hp hd).ne',
    log_mul hp.ne' hd.ne']
  ring

def slopeAt (n w l : ℝ) := 2-l*(w+n+1)
def disc (n m w l : ℝ) := slopeAt n w l^2 - 4*(1-l)*(m-l)/m
def probe (n m w l : ℝ) := (slopeAt n w l-sqrt (disc n m w l))/(2*(1-l))

lemma probe_root (h : Params n m l) (hd : 0 < slopeAt n w l) (hr : 0 < disc n m w l) :
    let z := probe n m w l
    0 < z ∧ T n m l (w*z) z = 0 ∧ 2*(1-l)*z < slopeAt n w l := by
  intro z
  have hp := sub_pos.mpr h.l1
  have hm := h.hm
  have hs := Real.sq_sqrt hr.le
  have hlt : sqrt (disc n m w l) < slopeAt n w l := by
    apply (sqrt_lt' hd).mpr
    unfold disc
    exact sub_lt_self _ (div_pos (mul_pos (by positivity) (sub_pos.mpr h.hlm)) hm)
  have he : 2*(1-l)*z = slopeAt n w l-sqrt (disc n m w l) := by
    unfold z probe; rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨div_pos (sub_pos.mpr hlt) (by positivity),?_,by linarith [sqrt_pos.mpr hr]⟩
  rw [show sqrt (disc n m w l) = slopeAt n w l-2*(1-l)*z by linarith] at hs
  unfold disc slopeAt at hs
  field_simp at hs
  apply (mul_eq_zero.mp (show (4*(1-l))*T n m l (w*z) z = 0 from ?_)).resolve_left
    (by positivity)
  unfold T S
  linear_combination -hs

lemma probe_zero (hm : 0 < m) (hm' : m < 1) (hd : 0 < slopeAt n w m) :
    Tendsto (probe n m w) (𝓝[<] m) (𝓝 0) ∧
    ∀ᶠ l in 𝓝[<] m, 0 < disc n m w l ∧ 0 < slopeAt n w l := by
  have hc : Continuous (disc n m w) := by unfold disc slopeAt; fun_prop
  have hs : Continuous (slopeAt n w) := by unfold slopeAt; fun_prop
  have hp : ContinuousAt (probe n m w) m := by
    unfold probe
    exact (hs.continuousAt.sub hc.continuousAt.sqrt).div
      (by fun_prop) (by have := sub_pos.mpr hm'; positivity)
  have he : disc n m w m = slopeAt n w m^2 := by simp [disc]
  have hz : probe n m w m = 0 := by simp [probe,he,sqrt_sq hd.le]
  have hr : 0 < disc n m w m := he.symm ▸ sq_pos_of_pos hd
  refine ⟨?_,
    ((hc.continuousAt.eventually (lt_mem_nhds hr)).and
      (hs.continuousAt.eventually (lt_mem_nhds hd))).filter_mono nhdsWithin_le_nhds⟩
  rw [← hz]
  exact hp.continuousWithinAt

theorem near_capacity (hn : 1 ≤ n) (hm : 0 < m) (hmn : m*(n+1) < 1)
    (hw : 0 < w) (hd : 0 < slopeAt n w m)
    (hcrit : C2 n m w = 0 → 0 < C3 n m w)
    (hlo : C2 n m w < 0 → m*(w+n) < 1)
    (hhi : 0 ≤ C2 n m w → 1 ≤ w) :
    ∀ᶠ l in 𝓝[<] m, Params n m l ∧ (∃ a b, Maximal n m l a b) ∧
      ∀ a b, Maximal n m l a b → (w*b ≤ a ↔ C2 n m w < 0) := by
  have hm' : m < 1 := by linarith [mul_pos hm (by linarith : 0 < n)]
  obtain ⟨ht,he⟩ := probe_zero hm hm' hd
  have hp : ∀ᶠ l in 𝓝[<] m, Params n m l := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm)] with l hl hl'
    exact ⟨hn,hm,hmn,hl',hl⟩
  have hr := (he.and hp).mono (fun l h => probe_root h.2 h.1.2 h.1.1)
  have ht' : Tendsto (probe n m w) (𝓝[<] m) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hr.mono fun _ h => h.1⟩
  have hl : Tendsto (fun l : ℝ => l) (𝓝[<] m) (𝓝 m) := nhdsWithin_le_nhds
  have ht₁ (x : ℝ) (hx : m*x < 1) :
      ∀ᶠ l in 𝓝[<] m, l*x + (1-l)*probe n m w l < 1 := by
    have hh := (hl.mul_const x).add (((tendsto_const_nhds (x := (1:ℝ))).sub hl).mul ht)
    rw [mul_zero,add_zero] at hh
    exact hh.eventually (gt_mem_nhds hx)
  have ht₂ : ∀ᶠ l in 𝓝[<] m, C2 n m w < 0 → l*(w+n)+(1-l)*probe n m w l < 1 := by
    by_cases h : C2 n m w < 0
    · exact (ht₁ _ (hlo h)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hh => False.elim (h hh)
  filter_upwards [hp,hr,ht.eventually (gt_mem_nhds zero_lt_one),
    (ht.const_mul w).eventually (gt_mem_nhds (by simp : w*0 < 1)),
    ht.eventually (near n m w),ht'.eventually (signs hm hcrit),
    ht₁ n (by linarith),ht₂] with l h hz hb hb' hg hh hs hu
  have hval := tangent_eval h hb hb' hg hz.2.1
  refine ⟨h,exists_max h,?_⟩
  intro a b hmax
  have htst := line_test h hmax hw hz.1 hb hb' hz.2.1 hs hz.2.2
  rw [hval] at htst
  exact ⟨fun hwb => lt_of_not_ge fun h' => (htst.2 (hh.2 h') (hhi h')).not_ge hwb,
    fun h' => htst.1 (hh.1 h') (hu h')⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe

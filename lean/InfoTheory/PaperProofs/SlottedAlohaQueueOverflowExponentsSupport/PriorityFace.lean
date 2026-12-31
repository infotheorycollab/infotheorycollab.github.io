module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.ServiceRoot
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Projection onto the second coordinate when the first queue has deterministic service
and Bernoulli arrivals. The second law need not be Bernoulli. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Edge

variable {a : ℝ} (ha : 0 < a) (ha' : a < 1) (B : ArrivalLaw)
  (C : TwoUserMprChannel) (p q : ℝ)
  (h₁ : C.mu1 p q = 1) (h₂ : C.mu2 p q = 0) (h₃ : C.mu12 p q = 0)

local notation "A₁" => bernoulliArrival a ha ha'
local notation "F" => phi12 A₁ B C p q
local notation "G" => phi2 A₁ B C q
local notation "K" => GammaBar A₁ B C p q
local notation "H" => GammaBar2 A₁ B C q

include h₁ h₂ h₃ in
theorem priority_reduction (x y : ℝ) :
    F x y = (1-a+a*x)*B.mgf y / x ∧
    G x y = (1-a+a*x)*B.mgf y * (1-C.nu2 q*(1-y⁻¹)) := by
  simp only [phi12,phi12Gen,phi2,phi2Gen,h₁,h₂,h₃,bernoulliArrival_mgf]
  constructor
  · ring
  · trivial

include h₁ h₂ h₃ in
theorem priority_interior_projection {y : ℝ} (hy : 0 < y) (hR : ↑y < B.radius) :
    (∃ x, (x,y) ∈ K) ↔ a * B.mgf y < 1 := by
  have hm := B.mgf_pos hy hR
  have he := mul_pos (sub_pos.mpr ha') hm
  constructor
  · rintro ⟨x,hx,_,_,_,h⟩
    change 0 < x at hx
    change F x y ≤ 1 at h
    rw [(priority_reduction ha ha' B C p q h₁ h₂ h₃ x y).1,div_le_iff₀ hx] at h
    by_contra! hn
    linarith [mul_le_mul_of_nonneg_right hn hx.le]
  · intro h
    let x := (1-a)*B.mgf y/(1-a*B.mgf y)
    have hp := sub_pos.mpr h
    have hx : 0 < x := div_pos he hp
    refine ⟨x,hx,WithTop.coe_lt_top _,hy,hR,?_⟩
    change F x y ≤ 1
    rw [(priority_reduction ha ha' B C p q h₁ h₂ h₃ x y).1,div_le_iff₀ hx]
    have : x*(1-a*B.mgf y) = (1-a)*B.mgf y := div_mul_cancel₀ _ hp.ne'
    linarith

include h₁ h₂ h₃ in
theorem priority_face_projection {y : ℝ} (hy : 0 < y) (hR : ↑y < B.radius)
    (hv : 0 < C.nu2 q) (hv' : C.nu2 q ≤ 1) :
    let d := 1 - C.nu2 q*(1-y⁻¹)
    let m := B.mgf y * (1-(1-a)*C.nu2 q*(1-y⁻¹))
    0 < d ∧ F d⁻¹ y = m ∧ G d⁻¹ y = m ∧
    (∀ x, 0 < x → x ≠ d⁻¹ → m < max (F x y) (G x y)) ∧
    ((∃ x, (x,y) ∈ K ∩ H) ↔ m ≤ 1) := by
  intro d m
  have hm := B.mgf_pos hy hR
  have hd : 0 < d := by unfold d; linarith [mul_pos hv (inv_pos.mpr hy)]
  have hr := priority_reduction ha ha' B C p q h₁ h₂ h₃
  have hm' : m = B.mgf y * (a + (1-a)*d) := by unfold m d; ring
  have hf : F d⁻¹ y = m := by rw [(hr _ _).1,hm']; field_simp; ring
  have hg : G d⁻¹ y = m := by
    rw [(hr _ _).2, hm']
    change (1-a+a*d⁻¹)*B.mgf y*d = _
    field_simp; ring
  have hu : ∀ x, 0 < x → x ≠ d⁻¹ → m < max (F x y) (G x y) := by
    intro x hx he
    rw [hm',(hr _ _).1,(hr _ _).2]
    rcases lt_or_gt_of_ne he with h|h
    · apply lt_max_of_lt_left
      rw [lt_div_iff₀ hx]
      rw [← one_div,lt_div_iff₀ hd] at h
      linarith [mul_pos (mul_pos hm (sub_pos.mpr ha')) (sub_pos.mpr h)]
    · apply lt_max_of_lt_right
      rw [← one_div,div_lt_iff₀ hd] at h
      change _ < (1-a+a*x)*B.mgf y*d
      linarith [mul_pos (mul_pos hm ha) (sub_pos.mpr h)]
  refine ⟨hd,hf,hg,hu,?_⟩
  constructor
  · rintro ⟨x,⟨hx,_,_,_,h⟩,_,_,_,_,k⟩
    by_cases he : x = d⁻¹
    · subst x; exact hf.ge.trans h
    exact (hu x hx he).le.trans (max_le h k)
  · intro h
    refine ⟨d⁻¹,?_,?_⟩
    · exact ⟨inv_pos.mpr hd,WithTop.coe_lt_top _,hy,hR,hf.le.trans h⟩
    · exact ⟨inv_pos.mpr hd,WithTop.coe_lt_top _,hy,hR,hg.le.trans h⟩


open Filter Topology Set

theorem mgf_continuous {y : ℝ} (hy : 0 < y) (hR : ↑y < B.radius) :
    ContinuousAt B.mgf y := by
  obtain ⟨z,hz,hz'⟩ : ∃ z : ℝ, y < z ∧ ↑z < B.radius := by
    cases he : B.radius with
    | top => exact ⟨y+1, by linarith, WithTop.coe_lt_top _⟩
    | coe w =>
      rw [he,WithTop.coe_lt_coe] at hR
      obtain ⟨z,u,v⟩ := exists_between hR
      exact ⟨z,u,WithTop.coe_lt_coe.mpr v⟩
  have hc : ContinuousOn B.mgf (Ioo 0 z) := by
    apply continuousOn_tsum (f := fun n x => B.pmf n * x^n)
      (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn)
      (B.summable_mgf z (hy.trans hz).le hz')
    rintro n x ⟨hx,hxz⟩
    have hp := B.pmf_nonneg n
    rw [Real.norm_of_nonneg (mul_nonneg hp (pow_nonneg hx.le _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxz.le _) hp
  exact hc.continuousAt (Ioo_mem_nhds hy hz)

include h₁ h₂ h₃ in
theorem priority_no_max :
    ¬ ∃ z ∈ K, ∀ w ∈ K, w.2 ≤ z.2 := by
  rintro ⟨⟨x,y⟩,hz,h⟩
  have hy : 0 < y := hz.2.2.1
  have hR : ↑y < B.radius := hz.2.2.2.1
  have hs := (priority_interior_projection ha ha' B C p q h₁ h₂ h₃ hy hR).mp ⟨x,hz⟩
  have hc : ContinuousAt (fun w => a * B.mgf w) y :=
    continuousAt_const.mul (mgf_continuous B hy hR)
  have he : ∀ᶠ w : ℝ in 𝓝[>] y, ↑w < B.radius := by
    cases hr : B.radius with
    | top => exact Eventually.of_forall (fun _ => WithTop.coe_lt_top _)
    | coe z =>
      rw [hr,WithTop.coe_lt_coe] at hR
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with w hw
      exact WithTop.coe_lt_coe.mpr hw
  have he' : ∀ᶠ w in 𝓝[>] y, y < w := self_mem_nhdsWithin
  have he'' : ∀ᶠ w in 𝓝[>] y, a * B.mgf w < 1 :=
    mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hs))
  obtain ⟨w,hw,hwy,hw'⟩ := (he.and (he'.and he'')).exists
  have ht : y < w := hwy
  obtain ⟨u,hu⟩ := (priority_interior_projection ha ha' B C p q h₁ h₂ h₃
    (hy.trans ht) hw).mpr hw'
  exact ht.not_ge (h (u,w) hu)

include h₁ h₂ h₃ in
theorem priority_unique_crossing (hs : B.IsSteep)
    (hv : 0 < C.nu2 q) (hv' : C.nu2 q ≤ 1)
    (hl : B.mean < (1-a)*C.nu2 q) :
    ∃ u r : ℝ, 1 < u ∧ 1 < r ∧ ↑r < B.radius ∧
      u = (1-C.nu2 q*(1-r⁻¹))⁻¹ ∧ B.mgf r*(1-(1-a)*C.nu2 q*(1-r⁻¹)) = 1 ∧
      F u r = 1 ∧ G u r = 1 ∧ (u,r) ∈ K ∩ H ∧
      (∀ w ∈ K ∩ H, w.2 ≤ r ∧ (w.2 = r → w.1 = u)) ∧
      (∀ x y : ℝ, 1 < x → 1 < y → ↑y < B.radius → F x y = 1 → G x y = 1 →
        x = u ∧ y = r) := by
  have hc : (1-a)*C.nu2 q < 1 := by linarith [mul_pos ha hv]
  obtain ⟨r,hr,hr',he,hclass⟩ := B.service_root hs hl hc
  let d := fun y : ℝ => 1-C.nu2 q*(1-y⁻¹)
  obtain ⟨hd,hf,hg,hu,hv₁⟩ := priority_face_projection ha ha' B C p q h₁ h₂ h₃ (zero_lt_one.trans hr) hr' hv hv'
  rw [he] at hf hg hu
  have hd' : d r < 1 := by
    have := inv_lt_one_of_one_lt₀ hr
    unfold d; linarith [mul_pos hv (sub_pos.mpr this)]
  have hrp := zero_lt_one.trans hr
  refine ⟨(d r)⁻¹,r,one_lt_inv₀ hd |>.mpr hd',hr,hr',rfl,he,hf,hg,
    ⟨⟨inv_pos.mpr hd,WithTop.coe_lt_top _,hrp,hr',hf.le⟩,
     ⟨inv_pos.mpr hd,WithTop.coe_lt_top _,hrp,hr',hg.le⟩⟩,?_,?_⟩
  · rintro ⟨x,y⟩ h
    have hy : 0 < y := h.1.2.2.1
    have hy' : ↑y < B.radius := h.1.2.2.2.1
    constructor
    · by_contra! hgt
      have hh := (priority_face_projection ha ha' B C p q h₁ h₂ h₃ hy hy' hv hv').2.2.2.2.mp ⟨x,h⟩
      exact hh.not_gt ((hclass y (hr.trans hgt) hy').2.mpr hgt)
    · change y = r → x = _
      rintro rfl
      by_contra hn
      exact (hu x h.1.1 hn).not_ge (max_le h.1.2.2.2.2 h.2.2.2.2.2)
  intro x y hx hy hy' hf' hg'
  have hx' := zero_lt_one.trans hx
  obtain ⟨hdy,hfy,hgy,_,_⟩ := priority_face_projection ha ha' B C p q h₁ h₂ h₃ (zero_lt_one.trans hy) hy' hv hv'
  have hxy : x = (d y)⁻¹ := by
    have heq : F x y * x * d y = G x y := by
      obtain ⟨hf₀,hg₀⟩ := priority_reduction ha ha' B C p q h₁ h₂ h₃ x y
      rw [hf₀,hg₀,div_mul_cancel₀ _ hx'.ne']
    rw [hf',hg',one_mul] at heq
    rw [← one_div,eq_div_iff hdy.ne']
    exact heq
  have hm := hclass y hy hy'
  rw [hxy,hfy] at hf'
  rw [hf'] at hm
  have h : y = r := le_antisymm (le_of_not_gt (mt hm.2.mpr (lt_irrefl _)))
    (le_of_not_gt (mt hm.1.mpr (lt_irrefl _)))
  exact ⟨h ▸ hxy,h⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Edge

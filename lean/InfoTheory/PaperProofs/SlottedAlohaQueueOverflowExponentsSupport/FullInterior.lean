import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Heavy

/-! Full N-dimensional collision-domain formulation of the heavy-traffic threshold.
The other N-1 coordinates need not agree when competing with the optimizer. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe
open Filter Topology Real Set

variable {k N : ℕ} {γ γc m l a b x y : ℝ}

def coord (x : ℝ) := 1-x⁻¹
def back (a : ℝ) := (1-a)⁻¹

lemma coord_lt (h : 0 < x) : coord x < 1 := sub_lt_self _ (inv_pos.mpr h)
lemma back_pos (h : a < 1) : 0 < back a := inv_pos.mpr (sub_pos.mpr h)
lemma coord_back (a : ℝ) : coord (back a) = a := by simp [coord,back]
lemma back_coord (x : ℝ) : back (coord x) = x := by simp [coord,back]
lemma ordered (hx : 0 < x) (hy : 0 < y) : coord x ≤ coord y ↔ x ≤ y := by
  unfold coord
  rw [sub_le_sub_iff_left, inv_le_inv₀ hy hx]

/-- One tagged coordinate and k arbitrary other coordinates. -/
def interior (m l x : ℝ) (y : Fin k → ℝ) :=
  bernMgf l x * (∏ i, bernMgf l (y i)) * (1-m*(coord x + ∑ i, coord (y i)))

def fullMax (k : ℕ) (m l x y : ℝ) :=
  0 < x ∧ 0 < y ∧ interior m l x (fun _ : Fin k => y) ≤ 1 ∧
  ∀ u : ℝ, 0 < u → ∀ v : Fin k → ℝ, (∀ i, 0 < v i) → interior m l u v ≤ 1 → u ≤ x

lemma M_coord (l x : ℝ) : M l (coord x) = bernMgf l x := by
  simp [M,coord,bernMgf,div_eq_mul_inv]

lemma mean_coord (hk : 1 ≤ (k:ℝ)) {v : Fin k → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ b : ℝ, b < 1 ∧ ∑ i, coord (v i) = (k:ℝ)*b := by
  have hk' := zero_lt_one.trans_le hk
  have h₀ : 1 ≤ k := by exact_mod_cast hk
  have hi := Finset.sum_lt_sum_of_nonempty
    (s := Finset.univ) (f := fun i => coord (v i)) (g := fun _ => (1:ℝ))
    ⟨⟨0,h₀⟩,Finset.mem_univ _⟩ (fun i _ => coord_lt (hv i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hi
  exact ⟨_,(div_lt_one hk').mpr hi,(mul_div_cancel₀ _ hk'.ne').symm⟩

lemma logged (h : Params k m l) (hx : 0 < x) {v : Fin k → ℝ}
    (hv : ∀ i, 0 < v i) (hb : b < 1) (he : ∑ i, coord (v i) = (k:ℝ)*b) :
    interior m l x v ≤ 1 ↔ log (M l (coord x)) +
      (∑ i, log (M l (coord (v i)))) + log (S k m (coord x) b) ≤ 0 := by
  have hm := Mpos h.hl h.l1 (coord_lt hx)
  have hp (i : Fin k) := Mpos h.hl h.l1 (coord_lt (hv i))
  have hg : 0 < ∏ i, M l (coord (v i)) := Finset.prod_pos fun i _ => hp i
  have hs := h.Sp (coord_lt hx) hb
  unfold interior
  rw [he]
  simp_rw [← M_coord]
  change M l (coord x)*(∏ i, M l (coord (v i)))*S k m (coord x) b ≤ 1 ↔ _
  rw [← log_le_log_iff (mul_pos (mul_pos hm hg) hs) one_pos,log_one,
    log_mul (mul_pos hm hg).ne' hs.ne',log_mul hm.ne' hg.ne',log_prod (fun i _ => (hp i).ne')]

lemma constant_iff (h : Params k m l) (hx : 0 < x) (hy : 0 < y) :
    interior m l x (fun _ : Fin k => y) ≤ 1 ↔ G k m l (coord x) (coord y) ≤ 0 := by
  rw [logged h hx (fun _ => hy) (coord_lt hy) (by simp)]
  simp [G]

lemma average_reduction (h : Params k m l) (hx : 0 < x) {v : Fin k → ℝ}
    (hv : ∀ i, 0 < v i) (hf : interior m l x v ≤ 1) :
    ∃ b : ℝ, (coord x,b) ∈ K k m l := by
  obtain ⟨b,hb,he⟩ := mean_coord h.hn hv
  have hg := (logged h hx hv hb he).mp hf
  have hsum : ∑ i, log ((1-coord (v i))/(1-b)) ≤ 0 := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      log_le_sub_one_of_pos (div_pos (sub_pos.mpr (coord_lt (hv i))) (sub_pos.mpr hb)))
    refine hs.trans ?_
    simp only [div_eq_mul_inv]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,he,← div_eq_mul_inv]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [sub_nonpos,div_le_iff₀ (sub_pos.mpr hb)]
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => M_support h.hl h.l1 hb (coord_lt (hv i)))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  have hp := div_pos (div_pos h.hl (sub_pos.mpr hb)) (Mpos h.hl h.l1 hb)
  refine ⟨b,coord_lt hx,hb,?_⟩
  change G k m l (coord x) b ≤ 0
  unfold G
  linarith only [hg,hs,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp.le) hsum]

lemma full_of_maximal (h : Params k m l) (hm : Maximal k m l a b) :
    fullMax k m l (back a) (back b) := by
  have ha := back_pos (show a < 1 from hm.1.1)
  have hb := back_pos (show b < 1 from hm.1.2.1)
  refine ⟨ha,hb,(constant_iff h ha hb).mpr ?_,?_⟩
  · rw [coord_back,coord_back]; exact hm.1.2.2
  intro u hu v hv hf
  obtain ⟨b',hb'⟩ := average_reduction h hu hv hf
  rw [← ordered hu ha,coord_back]
  exact hm.2 (coord u,b') hb'

lemma maximal_of_full (h : Params k m l) (hm : fullMax k m l x y) :
    Maximal k m l (coord x) (coord y) := by
  refine ⟨⟨coord_lt hm.1,coord_lt hm.2.1,(constant_iff h hm.1 hm.2.1).mp hm.2.2.1⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,hf⟩
  have hp := back_pos (show u < 1 from hu)
  have hp' := back_pos (show v < 1 from hv)
  change u ≤ coord x
  rw [← coord_back u,ordered hp hm.1]
  exact hm.2.2.2 _ hp _ (fun _ => hp') ((constant_iff h hp hp').mpr (by
    rw [coord_back,coord_back]; exact hf))

/-- Theorem 9, Part 1. For every load in a left neighborhood of saturation
there is a full-domain optimizer with equal rival coordinates. Every such
optimizer satisfies the printed test exactly when γ is above the critical root. -/
theorem heavy_traffic_iff (hN : 2 ≤ N) (hg : γ ∈ Ioo (0:ℝ) N)
    (hc : γc ∈ Ioo (0:ℝ) N) (hc' : wStarN N γc = RN N γc) :
    ∀ᶠ l in 𝓝[<] (rate N γ), 0 < l ∧ l < rate N γ ∧
      (∃ x y, fullMax (N-1) (rate N γ) l x y) ∧
      ∀ x y, fullMax (N-1) (rate N γ) l x y →
        1 < y ∧ y < x ∧
        ((1-x⁻¹)*(1-(1-γ/N)^(N-1)) ≥
          ((N-1:ℕ):ℝ)*(1-γ/N)^(N-1)*(1-y⁻¹) ↔ γc < γ) := by
  filter_upwards [classification hN hg hc hc'] with l h
  obtain ⟨hp,⟨a,b,hm⟩,hc₀⟩ := h
  refine ⟨hp.hl,hp.hlm,⟨_,_,full_of_maximal hp hm⟩,?_⟩
  intro x y hxy
  have hm' := maximal_of_full hp hxy
  obtain ⟨hy,hx,_⟩ := geometry hp hm'
  have hy₁ : 1 < y := by
    by_contra! he
    have := (ordered hxy.2.1 one_pos).mpr he
    simp [coord] at this
    exact hy.not_ge (by simpa [coord] using this)
  have hyx : y < x := lt_of_not_ge fun he => hx.not_ge ((ordered hxy.1 hxy.2.1).mpr he)
  exact ⟨hy₁,hyx,hc₀ _ _ hm'⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe

import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.ArcExpansion

/-! The entire B-control interval, not only crossings at the target.
The divided difference of the crossing product is strictly increasing.
For the persistent optimizer, the interior branch decreases right up
to the crossing, which therefore gives the true second exponent. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Real Set Filter Topology Slot Slot.Inputs
variable {a b p q x y z E : ℝ}

def slope (x a b q : ℝ) :=
  b/q*(x*(1-q)+q)+M x b*a*(1+q/U x q)-1

lemma difference (hx : 1 < x) (hq : q ∈ Ioo (0:ℝ) (cap x)) :
    M x b*arc2D q a x - 1 = q*σ x*slope x a b q := by
  have hu := (U_pos hx).mpr hq.2
  have h₀ := hq.1
  have hx₀ := zero_lt_one.trans hx
  have he : arc2D q a x = (1-q*σ x)*(1+q*σ x/U x q*a) := rfl
  rw [he]
  unfold slope M
  field_simp
  unfold U σ
  field_simp
  ring

lemma down_cap (hx : 1 < x) (hxy : x ≤ y) (hq : q ∈ Ioo (0:ℝ) (cap y)) :
    q ∈ Ioo (0:ℝ) (cap x) ∧ U y q ≤ U x q := by
  have hs : σ x ≤ σ y := sub_le_sub le_rfl
    (by simpa using one_div_le_one_div_of_le (zero_lt_one.trans hx) hxy)
  have hu : U y q ≤ U x q := sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hq.1.le)
  exact ⟨⟨hq.1,(U_pos hx).mp (((U_pos (hx.trans_le hxy)).mpr hq.2).trans_le hu)⟩,hu⟩

lemma slope_strict (ha : 0 < a) (hb : 0 < b) (hx : 1 < x) (hxy : x < y)
    (hq : q ∈ Ioo (0:ℝ) (cap y)) : slope x a b q < slope y a b q := by
  have hy := hx.trans hxy
  obtain ⟨hq',hu⟩ := down_cap hx hxy.le hq
  have h₁ := (U_pos hy).mpr hq.2
  have h₂ := (U_pos hx).mpr hq'.2
  have h₃ := hq.2.trans (cap_lt hy)
  have hf := mul_lt_mul_of_pos_left
    (show x*(1-q)+q < y*(1-q)+q by nlinarith) (div_pos hb hq.1)
  have hm : M x b ≤ M y b := by unfold M; nlinarith
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right hm ha.le)
    (add_le_add (le_refl (1:ℝ)) (div_le_div_of_nonneg_left hq.1.le h₁ hu))
    (add_nonneg zero_le_one (div_pos hq.1 h₂).le)
    (mul_pos (zero_lt_one.trans (M_gt hy hb)) ha).le
  unfold slope;linarith only [hf,ht]

lemma down_bound (ha : 0 < a) (hb : 0 < b) (hx : 1 < x) (hxy : x ≤ y)
    (hq : q ∈ Ioo (0:ℝ) (cap y)) (hD : Bound y b a q) : Bound x b a q := by
  obtain ⟨hq',_⟩ := down_cap hx hxy hq
  rcases hxy.eq_or_lt with h|h
  · exact h.symm ▸ hD
  have hl := sub_nonpos.mpr hD
  rw [difference (hx.trans h) hq] at hl
  have hs := nonpos_of_mul_nonpos_right hl (mul_pos hq.1 (tilt (hx.trans h)).1)
  unfold Bound
  rw [← sub_nonpos,difference hx hq']
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hq.1 (tilt hx).1).le
    ((slope_strict ha hb hx h hq).le.trans hs)

theorem stationary_closure (h : 2 < E) (ha : lam1Join E ≤ a)
    (H : Inputs a b p q) (L : Law a b p q)
    (hq : q < cap E) (ht : ∃ r, log E ≤ r ∧
      Tendsto (Rows.exponent (H.kernel L) Prod.fst) atTop (𝓝 r))
    (hD : 1+(E-1)*b ≤ 1/arc2D q a E) :
    b ≤ arc1Lam2 a E ∧ (b = arc1Lam2 a E → p = 1 ∧ q = arc1P2Star a E) := by
  have hE : 1 < E := by linarith
  have hq' : q ∈ Ioo (0:ℝ) (cap E) := ⟨H.hq.1,hq⟩
  exact closure h ha H.ha.2 H.hb.1 ⟨H.hp.1.le,H.hp.2⟩ hq'
    (((H.left L).criterion hE).mp ht) ((le_div_iff₀ (D_pos hE H.ha.1 hq')).mp hD)

/-- This upper bound applies even if the curves cross above the target and
a different point realizes the true exponent. -/
theorem interval (h : 2 < E) (ha : lam1Join E ≤ a) (ha' : a < 1)
    (hb : 0 < b) (ho : OK E a b p q)
    (hc : ∃ y, E ≤ y ∧ Crossing y b a q p) :
    b ≤ arc1Lam2 a E ∧ (b = arc1Lam2 a E → p = 1 ∧ q = arc1P2Star a E) := by
  have ha₀ := (joinRootV_props h).2.2.2.2.1.trans_le ha
  have hE : 1 < E := by linarith
  obtain ⟨y,hy,hc'⟩ := hc
  obtain ⟨t,ht⟩ := ho.2.2.1
  obtain ⟨hq,he⟩ := exposed (hE.trans_le hy) hb ha₀ ho.2.1
    (endpoint hE ha₀ hb ho.1 ht).1 hc'
  exact closure h ha ha' hb ho.1 (down_cap hE hy hq).1 ho.2.2.1
    (down_bound ha₀ hb hE hy hq he.le)

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end

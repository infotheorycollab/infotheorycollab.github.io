import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.GraphFamily

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
open ConicModel UniformInstance ArcBounds MovingLines MvPolynomial VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}

def sumSet (inst : VLSAInstance F (K-3) 1 K) : Set ℝ :=
  (fun R => ∑ i, R i) '' inst.R_lin
def discounted (m : Fin K → ℕ) (w : ℝ) (i : Fin K) : ℝ := 1 - m i * w

lemma direct {inst : VLSAInstance F (K-3) 1 K} (H : AdaptedBasis inst 2) {m n : Fin K → ℕ}
    (h1 : ∀ i, m i + n i = 1) (hc : Curve (point H) outside m 2) :
    discounted m (1/2) ∈ inst.R_lin_single 2 := by
  let a (i : Fin K) : ℝ := 2 - m i
  have ha (i : Fin K) : a i = 2 ∨ a i = 1 ∧ eval (point H i) outside = 0 := by
    rcases show m i = 0 ∨ m i = 1 by have := h1 i;omega with h|h
    · exact Or.inl (by simp [a,h])
    exact Or.inr ⟨by norm_num [a,h],(mvPolyMult_pos_iff hc.ne).mp (by rw [hc.profile,h])⟩
  have he : discounted m (1/2) = fun i => a i / 2 := by ext i;unfold discounted a;ring
  rw [he]
  exact split_single H _ outside_base _ ha

theorem totals (hK : 8 ≤ K) (hF : K^2 ≤ Fintype.card F)
    (s r : ℕ) (h : s+r = K) (hm : 2*r+4 ≤ s) :
    ∃ inst : VLSAInstance F (K-3) 1 K, common inst ∧
      IsLeast (sumSet inst) ((K:ℝ)-s/2) ∧
      ∃ R ∈ inst.R_lin_single 2, ∑ i, R i = (K:ℝ)-s/2 := by
  obtain ⟨inst,H,m,n,hu,h1,hs,hr,hc,_⟩ := construct hK hF s r h
  have hd := direct H h1 hc
  have ht : ∑ i, discounted m (1/2) i = (K:ℝ)-s/2 := by
    simp only [discounted,Finset.sum_sub_distrib,← Finset.sum_mul,← Nat.cast_sum,hs]
    simp;ring
  refine ⟨inst,hu,⟨⟨_,subset_closure (Set.mem_iUnion.mpr ⟨_,hd⟩),ht⟩,?_⟩,_,hd,ht⟩
  rintro _ ⟨R,hR,rfl⟩
  simpa [hs] using sum_many H hc h1 (by rw [hs,hr];exact hm) R hR

lemma spare {inst : VLSAInstance F (K-3) 1 K} (hK : 8 ≤ K) (hu : common inst) {r : ℕ}
    {m n : Fin K → ℕ} (h1 : ∀ i, m i+n i = 1) (hr : ∑ i, n i = r) (hr5 : 5 ≤ r) :
    discounted n (2/r) ∈ inst.R_lin := by
  have hv := valid (inst := inst) (d := 2) (by omega) hu.2
  apply P_bin_sub_R_lin inst (uniformRegion_sub_bin inst (by omega : 2 < K) hv ?_)
  have hh : (5:ℝ) ≤ r := by exact_mod_cast hr5
  have hp : (0:ℝ) < r := by linarith
  constructor
  · intro i
    have he : (n i:ℝ) ≤ 1 := by exact_mod_cast (show n i ≤ 1 by have := h1 i;omega)
    unfold discounted
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  · have he (i : Fin K) : max 0 (1-discounted n (2/r) i) = (n i:ℝ)*(2/r) := by
      unfold discounted;rw [sub_sub_cancel,max_eq_right (by positivity)]
    simp_rw [he,← Finset.sum_mul,← Nat.cast_sum,hr,Nat.cast_ofNat]
    exact (mul_div_cancel₀ _ hp.ne').le

theorem interval (hK : 8 ≤ K) (hF : K^2 ≤ Fintype.card F)
    (s r : ℕ) (h : s+r = K) (hr5 : 5 ≤ r) (hm : 2*r ≤ s) :
    ∃ inst : VLSAInstance F (K-3) 1 K, common inst ∧
      1-2/((r:ℝ)+2) ≤ inst.R_Z_lin_star ∧ inst.R_Z_lin_star ≤ 1-2/((r:ℝ)+4) := by
  obtain ⟨inst,H,m,n,hu,h1,hs,hr,hc,ht⟩ := construct hK hF s r h
  have hl := symmetric_many H hc ht inside_base h1 hs hr hr5 hm
  have hd : discounted m (1/2) ∈ inst.R_lin :=
    subset_closure (Set.mem_iUnion.mpr ⟨2,direct H h1 hc⟩)
  have hn := spare hK hu h1 hr hr5
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have cv : Convex ℝ inst.R_lin := (R_lin_structure inst).2.1
  have hx := cv hd hn (by positivity : 0 ≤ 4/((r:ℝ)+4)) (by positivity : 0 ≤ (r:ℝ)/(r+4))
    (by field_simp <;> ring)
  have he : (4/((r:ℝ)+4)) • discounted m (1/2) + ((r:ℝ)/(r+4)) • discounted n (2/r)
      = fun _ => 1 - 2/((r:ℝ)+4) := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,discounted]
    have he : (m i:ℝ)+n i = 1 := by exact_mod_cast h1 i
    field_simp; linarith
  rw [he] at hx
  refine ⟨inst,hu,hl,csInf_le ?_ hx⟩
  refine ⟨0,fun t ht' => ?_⟩
  have hb := through_base H ht inside_base (fun _ => t) ht'
  rw [← Finset.sum_mul,← Nat.cast_sum,hr] at hb
  norm_num at hb
  have hr' : (5:ℝ) ≤ r := by exact_mod_cast hr5
  by_contra! hz
  nlinarith

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs

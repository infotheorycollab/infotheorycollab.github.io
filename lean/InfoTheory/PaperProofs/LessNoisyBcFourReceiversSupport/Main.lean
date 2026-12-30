import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Operational
import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.CitedInputs

/-! The pre-optimized converse for the capacity region, and its immediate consequences. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Z Y₁ Y₂ Y₃ Y₄ D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype Y₃] [Fintype Y₄] [Fintype D]

/-- Weighted sum of a rate vector. -/
def dot (a₁ a₂ a₃ a₄ : ℝ) (r : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  a₁ * r.1 + a₂ * r.2.1 + a₃ * r.2.2.1 + a₄ * r.2.2.2

lemma dot_closed (a₁ a₂ a₃ a₄ h : ℝ) : IsClosed {r | dot a₁ a₂ a₃ a₄ r ≤ h} := by
  unfold dot
  exact isClosed_le (by fun_prop) continuous_const

/-- **Support-function form.** At weights for which the pre-optimized functional satisfies the
history condition, every bound on the superposition region bounds the capacity region. -/
theorem support_le (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    {a₁ a₂ a₃ a₄ h : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄)
    (dom : Dom (pre (bc4Marg1 W) (bc4Marg2 W) a₁ a₂) (bc4Marg2 W) (bc4Marg3 W))
    (hS : ∀ r ∈ supCoding4Region W, dot a₁ a₂ a₃ a₄ r ≤ h) :
    ∀ r ∈ bc4CapacityRegion W, dot a₁ a₂ a₃ a₄ r ≤ h := by
  have B : Bnd (bc4Marg1 W) (bc4Marg2 W) (bc4Marg3 W) (bc4Marg4 W) a₁ a₂ a₃ a₄ h :=
    bnd_of_reg fun r hr => hS r (supCoding_eq W ▸ subset_closure hr)
  have T := tensor h1 h2 h4 hW.2.2 B (c := 0) fun n M _ q hq => top_pre h1 h2 hW.1 dom n M q hq
  simp only [add_zero] at T
  exact fun r hr => closure_minimal (fun s hs => rate_le_of_bnd W h1 h2 h3 h4 T hs)
    (dot_closed a₁ a₂ a₃ a₄ h) hr

/-- **Excess bound.** Without any curvature condition the capacity region exceeds the
superposition region by at most `max_p (λ₁ I(X;Y₁) - λ₂ I(X;Y₂))` in every direction. -/
theorem support_excess (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    {a₁ a₂ a₃ a₄ h c : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄)
    (hc : ∀ v : X → ℝ, 0 ≤ v →
      a₁ * prof (bc4Marg1 W) v - a₂ * prof (bc4Marg2 W) v ≤ c * ∑ x, v x)
    (hS : ∀ r ∈ supCoding4Region W, dot a₁ a₂ a₃ a₄ r ≤ h) :
    ∀ r ∈ bc4CapacityRegion W, dot a₁ a₂ a₃ a₄ r ≤ h + c := by
  have B : Bnd (bc4Marg1 W) (bc4Marg2 W) (bc4Marg3 W) (bc4Marg4 W) a₁ a₂ a₃ a₄ h :=
    bnd_of_reg fun r hr => hS r (supCoding_eq W ▸ subset_closure hr)
  have T := tensor h1 h2 h4 hW.2.2 B fun n M _ q hq =>
    top_excess h1 h2 hW.1 hW.2.1 hc n M q hq
  exact fun r hr => closure_minimal (fun s hs => rate_le_of_bnd W h1 h2 h3 h4 T hs)
    (dot_closed a₁ a₂ a₃ a₄ (h + c)) hr

lemma dom_congr {F G : (X → ℝ) → ℝ} (h : ∀ v, 0 ≤ v → F v = G v) {A : DMC X Y} {B : DMC X Z}
    (hG : Dom G A B) : Dom F A B := by
  intro u hu
  simp only [h _ (push_nonneg A hu _), h _ (push_nonneg B hu _)]
  exact hG u hu

lemma dom_scale (C : DMC X D) {A : DMC X Y} {B : DMC X Z} (h : IsLessNoisy A B) {c : ℝ}
    (hc : 0 ≤ c) : Dom (fun v => c * prof C v) A B := by
  intro u hu
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (dom_prof C h u hu) hc

lemma env_eq {f : (X → ℝ) → ℝ} (hf : Nice f) (hs : Sup f) {v : X → ℝ} (hv : 0 ≤ v) :
    env f v = f v := le_antisymm (env_le hs (fun _ _ => le_rfl) hv) (le_env hf hv)

/-- When `λ₁ ≥ λ₂` the history condition holds automatically. -/
lemma dom_of_ge {W₁ : DMC X Y₁} {W₂ : DMC X Y₂} {W₃ : DMC X Y₃} (h12 : IsLessNoisy W₁ W₂)
    (h23 : IsLessNoisy W₂ W₃) {a₁ a₂ : ℝ} (h2 : 0 ≤ a₂) (h : a₂ ≤ a₁) :
    Dom (pre W₁ W₂ a₁ a₂) W₂ W₃ := by
  have h1 : 0 ≤ a₁ := h2.trans h
  have hs : Sup (diff W₁ W₂ a₁ a₂) := by
    intro D _ u hu
    have a := prof_sup W₁ D u hu
    have b := ln_mi h12 u hu
    rw [← gap_prof, ← gap_prof] at b
    have e : gap (diff W₁ W₂ a₁ a₂) u =
        (a₁ - a₂) * gap (prof W₁) u + a₂ * (gap (prof W₁) u - gap (prof W₂) u) := by
      unfold gap diff
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith) a) (mul_nonneg h2 (by linarith))
  refine dom_congr (fun v hv => ?_) (dom_scale W₁ h23 h1)
  unfold pre
  rw [env_eq (diff_nice h1 h2) hs hv]
  unfold diff
  ring

/-- **Pre-optimized converse.** If the functional `λ₂J₂ + cav(λ₁J₁ - λ₂J₂)` satisfies the history
condition for all `0 ≤ λ₁ ≤ λ₂`, then the capacity region is inside the superposition region. -/
theorem capacity_subset (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    (dom : ∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ →
      Dom (pre (bc4Marg1 W) (bc4Marg2 W) a₁ a₂) (bc4Marg2 W) (bc4Marg3 W)) :
    bc4CapacityRegion W ⊆ supCoding4Region W := by
  apply closure_minimal _ isClosed_closure
  intro r hr
  by_contra hn
  change r ∉ supCoding4Region W at hn
  rw [supCoding_eq] at hn
  obtain ⟨a₁, a₂, a₃, a₄, h, h1, h2, h3, h4, hs, hlt⟩ :=
    separate ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩ hn
  have d : Dom (pre (bc4Marg1 W) (bc4Marg2 W) a₁ a₂) (bc4Marg2 W) (bc4Marg3 W) := by
    rcases le_total a₁ a₂ with l | l
    · exact dom a₁ a₂ h1 l
    · exact dom_of_ge hW.1 hW.2.1 h2 l
  have := support_le W hW h1 h2 h3 h4 d (h := h) (fun s hs' => by
    rw [supCoding_eq] at hs'
    exact closure_minimal (fun t ht => hs t ht) (dot_closed a₁ a₂ a₃ a₄ h) hs') r (subset_closure hr)
  exact absurd this (not_le.mpr hlt)

theorem capacity_eq (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    (sup : SuperpositionAchievable W) (h : bc4CapacityRegion W ⊆ supCoding4Region W) :
    bc4CapacityRegion W = supCoding4Region W := h.antisymm (sup hW)

lemma pre_hom {W₁ : DMC X Y₁} {W₂ : DMC X Y₂} {a₁ a₂ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) :
    Hom (pre W₁ W₂ a₁ a₂) := fun c v hc hv => by
  unfold pre
  rw [prof_hom _ c v hc hv, env_hom (diff_nice h1 h2) c v hc hv]
  ring

lemma gap_pre {W₁ : DMC X Y₁} {W₂ : DMC X Y₂} {a₁ a₂ : ℝ} (u : D → X → ℝ) :
    gap (pre W₁ W₂ a₁ a₂) u = a₂ * gap (prof W₂) u + gap (env (diff W₁ W₂ a₁ a₂)) u := by
  unfold gap pre
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma pre_sup {W₁ : DMC X Y₁} {W₂ : DMC X Y₂} {a₁ a₂ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) :
    Sup (pre W₁ W₂ a₁ a₂) := fun D _ u hu => by
  rw [gap_pre]
  exact add_nonneg (mul_nonneg h2 (prof_sup W₂ D u hu)) (env_sup (diff_nice h1 h2) D u hu)

/-- Stochastic degradation. -/
def IsDegraded (A : DMC X Y) (B : DMC X Z) : Prop :=
  ∃ Q : DMC Y Z, ∀ x z, B.trans x z = ∑ y, A.trans x y * Q.trans y z

/-- If receiver 3 is degraded from receiver 2, superposition coding is optimal. -/
theorem converse_of_degraded (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    (h : IsDegraded (bc4Marg2 W) (bc4Marg3 W)) : bc4CapacityRegion W ⊆ supCoding4Region W := by
  obtain ⟨Q, hQ⟩ := h
  exact capacity_subset W hW fun a₁ a₂ h1 h => dom_degraded (pre_hom h1 (h1.trans h))
    (pre_sup h1 (h1.trans h)) Q hQ

lemma prof_joint (A : DMC X Y) (P : ProbDist X) : prof A P.pmf = A.mutualInfo P := by
  rw [← mi_channel A P.nonneg, mi_comm]
  exact mi_dist (A.joint P)

/-- Homogeneous functionals that agree on probability vectors agree on nonnegative vectors. -/
lemma hom_ext {F G : (X → ℝ) → ℝ} (hF : Hom F) (hG : Hom G)
    (h : ∀ P : ProbDist X, F P.pmf = G P.pmf) {v : X → ℝ} (hv : 0 ≤ v) : F v = G v := by
  have m0 : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ => hv x
  rcases m0.eq_or_lt with e | e
  · have : v = 0 := by
      funext x
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hv x).mp e.symm x (Finset.mem_univ x)
    rw [this, hF.zero, hG.zero]
  · let P : ProbDist X := ⟨fun x => v x / ∑ x, v x, fun x => div_nonneg (hv x) m0, by
      rw [← Finset.sum_div]; exact div_self e.ne'⟩
    have : v = (∑ x, v x) • P.pmf := by
      funext x
      exact (mul_div_cancel₀ _ e.ne').symm
    rw [this, hF _ _ m0 P.nonneg, hG _ _ m0 P.nonneg, h]

/-- If the mutual informations of the top two receivers are proportional, superposition coding
is optimal. -/
theorem converse_of_proportional (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    {κ : ℝ} (hκ : ∀ P : ProbDist X, (bc4Marg1 W).mutualInfo P = κ * (bc4Marg2 W).mutualInfo P) :
    bc4CapacityRegion W ⊆ supCoding4Region W := by
  have e {v : X → ℝ} (hv : 0 ≤ v) : prof (bc4Marg1 W) v = κ * prof (bc4Marg2 W) v :=
    hom_ext (G := fun v => κ * prof (bc4Marg2 W) v) (prof_hom _)
      (fun c v hc hv => by dsimp only; rw [prof_hom _ c v hc hv]; ring)
      (fun P => by rw [prof_joint, prof_joint, hκ]) hv
  refine capacity_subset W hW fun a₁ a₂ h1 h => ?_
  have h2 := h1.trans h
  have hn := diff_nice (W₁ := bc4Marg1 W) (W₂ := bc4Marg2 W) h1 h2
  have de {v : X → ℝ} (hv : 0 ≤ v) : diff (bc4Marg1 W) (bc4Marg2 W) a₁ a₂ v =
      (a₁ * κ - a₂) * prof (bc4Marg2 W) v := by unfold diff; rw [e hv]; ring
  rcases le_total a₂ (a₁ * κ) with l | l
  · have hs : Sup (diff (bc4Marg1 W) (bc4Marg2 W) a₁ a₂) := fun D _ u hu => by
      have := mul_nonneg (sub_nonneg.mpr l) (prof_sup (bc4Marg2 W) D u hu)
      unfold gap at this ⊢
      rw [de (Finset.sum_nonneg fun d _ => hu d)]
      simp only [de (hu _), ← Finset.mul_sum, ← mul_sub]
      exact this
    refine dom_congr (fun v hv => ?_) (dom_scale (bc4Marg2 W) hW.2.1 (h2.trans l))
    unfold pre
    rw [env_eq hn hs hv, de hv]
    ring
  · refine dom_congr (fun v hv => ?_) (dom_scale (bc4Marg2 W) hW.2.1 h2)
    have : env (diff (bc4Marg1 W) (bc4Marg2 W) a₁ a₂) v = 0 := by
      refine le_antisymm (env_le (G := fun _ => 0) (fun D _ u hu => by simp [gap])
        (fun v hv => ?_) hv) (env_diff_nonneg h1 h2 hv)
      rw [de hv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (prof_nonneg _ hv)
    unfold pre
    rw [this, add_zero]

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end

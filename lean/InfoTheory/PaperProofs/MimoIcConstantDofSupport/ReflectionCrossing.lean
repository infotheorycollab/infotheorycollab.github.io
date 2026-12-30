import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReflectionHull
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeBasics

/-! Evaluate the crossing of the attainable hull directly from its two
supporting lines and the attainable intermediate vertex. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection

variable {K M N a b c L H : ℕ}

theorem crossing_upper (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    {s t v : ℝ} (ht : 0 ≤ t)
    (h : ∀ p : DimensionPair M N, Attainable K M N p →
      s*p.1.val ≤ t*p.2.val + v) :
    (s+t)*envelopeDoF K M N ≤ t*N + v := by
  obtain ⟨hx,hy⟩ := (envelope_crossing_bounds hK hM hN).2.2.1.1
  obtain ⟨w,hw,hz,hm,hu,hv⟩ := envelope_minimum (K:=K) (N:=N) hM hx
  have he : (∑ p, s*(w p*p.1.val)) ≤ ∑ p, (t*(w p*p.2.val)+v*w p) := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : Attainable K M N p
    · linarith only [mul_le_mul_of_nonneg_left (h p hp) (hw p)]
    · simp [hz p hp]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    hu,hv,hm,mul_one] at he
  change envelopeDoF K M N + envelope K M N (envelopeDoF K M N) ≤ (N:ℝ) at hy
  linarith only [he,mul_le_mul_of_nonneg_left hy ht]

theorem segment_lower (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    {p q : DimensionPair M N} (hp : Attainable K M N p) (hq : Attainable K M N q)
    {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    (h : (1-u)*p.1.val+u*q.1.val+((1-u)*p.2.val+u*q.2.val) ≤ N) :
    (1-u)*p.1.val+u*q.1.val ≤ envelopeDoF K M N := by
  have h₁ := sub_nonneg.mpr hu.2
  have h₂ : 1-u+u = 1 := by ring
  have hp' : (p.1.val:ℝ) ∈ Set.Icc 0 (M:ℝ) :=
    ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ p.1.isLt⟩
  have hq' : (q.1.val:ℝ) ∈ Set.Icc 0 (M:ℝ) :=
    ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ q.1.isLt⟩
  have hf := envelope_convex (K:=K) (N:=N) hM
  apply (envelope_crossing_bounds hK hM hN).2.2.1.2
  refine ⟨hf.1 hp' hq' h₁ hu.1 h₂,?_⟩
  exact (add_le_add le_rfl ((hf.2 hp' hq' h₁ hu.1 h₂).trans
    (add_le_add (mul_le_mul_of_nonneg_left (envelope_le_attainable hM hp) h₁)
      (mul_le_mul_of_nonneg_left (envelope_le_attainable hM hq) hu.1)))).trans h

def crossing (M N a b c : ℕ) : ℝ :=
  min ((a:ℝ)*N/(a+b:ℝ)) ((a:ℝ)*M/(a+c:ℝ))

theorem Hull.upper (h : Hull K M N a b c L H) (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (ha : 0 < a) : envelopeDoF K M N ≤ crossing M N a b c := by
  refine le_min ((le_div_iff₀ (by positivity)).mpr ?_) ((le_div_iff₀ (by positivity)).mpr ?_)
  · have he := crossing_upper hK hM hN (s:=b) (t:=a) (v:=0) (by positivity)
      (fun p hp => by rw [add_zero]; exact_mod_cast (h.bounds p hp).1)
    linarith
  · have he := crossing_upper hK hM hN (s:=a) (t:=c) (v:=(a:ℝ)*M-c*N)
      (by positivity) (fun p hp => by
        have hh : (c:ℝ)*N+a*p.1.val ≤ a*M+(c:ℝ)*p.2.val := by
          exact_mod_cast (h.bounds p hp).2
        linarith)
    linarith

theorem fraction {n d : ℝ} (hn : 0 < n) (hd : n ≤ d) :
    ∃ u : ℝ, (0 ≤ u ∧ u ≤ 1) ∧ u*d = n := by
  have h := hn.trans_le hd
  exact ⟨n/d,⟨div_nonneg hn.le h.le,(div_le_one h).mpr hd⟩,div_mul_cancel₀ _ h.ne'⟩

theorem Hull.value (h : Hull K M N a b c L H) (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (ha : 0 < a) : envelopeDoF K M N = crossing M N a b c := by
  refine le_antisymm (h.upper hK hM hN ha) ?_
  obtain ⟨p,hp,hx,hy⟩ := h.mid
  have hx' : (p.1.val:ℝ) = a*(L:ℝ) := by exact_mod_cast hx
  have hy' : (p.2.val:ℝ) = b*(L:ℝ) := by exact_mod_cast hy
  have h₁ : (M:ℝ) = a*(L:ℝ)+c*(H:ℝ) := by exact_mod_cast h.tx
  have h₂ : (N:ℝ) = b*(L:ℝ)+a*(H:ℝ) := by exact_mod_cast h.rx
  rcases le_total H L with hle|hle
  · obtain ⟨u,hu,he⟩ := fraction (show 0 < (N:ℝ) by positivity)
      (show (N:ℝ) ≤ (a+b:ℝ)*L by
        linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle : (H:ℝ) ≤ L) (Nat.cast_nonneg (α:=ℝ) a)])
    have hm := segment_lower hK hM hN (attainable_origin K M N) hp hu (by
      simp only [origin,Fin.val_zero,Nat.cast_zero,hx',hy']
      linarith only [he])
    simp only [origin,Fin.val_zero,Nat.cast_zero,hx',mul_zero,zero_add] at hm
    refine (min_le_left _ _).trans (le_trans ?_ hm)
    rw [div_le_iff₀ (by positivity)]
    linarith only [congrArg (fun t => (a:ℝ)*t) he]
  · obtain ⟨u,hu,he⟩ := fraction (show 0 < (M:ℝ) by positivity)
      (show (M:ℝ) ≤ (a+c:ℝ)*H by
        linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle : (L:ℝ) ≤ H) (Nat.cast_nonneg (α:=ℝ) a)])
    have hm := segment_lower hK hM hN (attainable_full K M N) hp hu (by
      simp only [full,Fin.val_last,hx',hy']
      linarith only [he,congrArg (u * ·) h₁,congrArg (u * ·) h₂])
    simp only [full,Fin.val_last,hx'] at hm
    refine (min_le_right _ _).trans (le_trans ?_ hm)
    rw [div_le_iff₀ (by positivity)]
    have he' : (1-u)*M+u*(a*(L:ℝ)) = u*(a*(H:ℝ)) := by
      linarith only [he,congrArg (u * ·) h₁]
    rw [he']
    linarith only [congrArg (fun t => (a:ℝ)*t) he]

open Lean in
run_cmd do
  for decl in #[``crossing_upper,``segment_lower,``Hull.upper,``fraction,``Hull.value] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection

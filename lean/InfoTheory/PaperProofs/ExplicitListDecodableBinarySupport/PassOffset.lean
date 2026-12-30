import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassGrid
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassShell

/-! Rounding a profile to shell weights while preserving a uniform entropy gap. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set

structure Offset (s ξ η : ℝ) : Prop where
  base : 0 ≤ s
  pos : 0 < ξ
  top : s+2*ξ < 1/2
  gap : 0 < η
  sep : ∀ t ∈ Icc (0:ℝ) s, c (t+ξ)+η ≤ c t

variable {m N : ℕ} {s ξ η r : ℝ}

lemma offset_exists (hs : 0 ≤ s) (hx : 0 < ξ) (ht : s+2*ξ < 1/2) :
    ∃ η, Offset s ξ η := by
  have hc : Continuous (fun t => c t-c (t+ξ)) :=
    c_cont.sub (c_cont.comp (continuous_id.add continuous_const))
  obtain ⟨t,h₁,h₂⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) hc.continuousOn
  have hh := c_strict (show t ∈ Icc (0:ℝ) (1/2) from ⟨h₁.1,by linarith [h₁.2]⟩)
    (show t+ξ ∈ Icc (0:ℝ) (1/2) from ⟨by linarith [h₁.1],by linarith [h₁.2]⟩)
    (lt_add_of_pos_right _ hx)
  exact ⟨_,hs,hx,ht,sub_pos.mpr hh,fun x hy => (le_sub_iff_add_le'.mp (h₂ hy))⟩

def rounded (m : ℕ) (ξ t : ℝ) := ⌊(t+2*ξ)*m⌋₊

lemma Offset.round (h : Offset s ξ η) (hm : 1 ≤ ξ*m) {t : ℝ} (ht : t ∈ Icc (0:ℝ) s) :
    (rounded m ξ t:ℝ) ≤ (t+2*ξ)*m ∧ rounded m ξ t ≤ m ∧
    c ((rounded m ξ t:ℝ)/m)+η ≤ c t := by
  have hx := h.pos
  have hp : (0:ℝ)<m := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hx.le hn]
  have hn := Nat.floor_le (mul_nonneg (show 0 ≤ t+2*ξ by linarith [ht.1]) hp.le)
  have hk := Nat.lt_floor_add_one ((t+2*ξ)*m)
  change (rounded m ξ t:ℝ) ≤ _ at hn
  change _ < (rounded m ξ t:ℝ)+1 at hk
  have hl : t+ξ ≤ (rounded m ξ t:ℝ)/m := (le_div_iff₀ hp).mpr (by linarith)
  have hu := (div_le_iff₀ hp).mpr hn
  have hb : (rounded m ξ t:ℝ)/m ≤ 1/2 := by linarith [h.top,ht.2]
  have h₁ := (div_le_one hp).mp (show (rounded m ξ t:ℝ)/m ≤ 1 by linarith)
  refine ⟨hn,Nat.cast_le.mp h₁,?_⟩
  have hc := c_strict.antitoneOn
    (show t+ξ ∈ Icc (0:ℝ) (1/2) from ⟨by linarith [ht.1],hl.trans hb⟩)
    (show (rounded m ξ t:ℝ)/m ∈ Icc (0:ℝ) (1/2) from ⟨by positivity,hb⟩) hl
  exact (add_le_add_left hc η).trans (h.sep t ht)

def plan (hr : r ∈ Ioo (0:ℝ) 1) (h : Offset (u r) ξ η) (hm : 1 ≤ ξ*m) :
    Schedule (Fin N) m where
  r i := rounded m ξ (profile r (point i))
  bound i := (h.round hm (profile_mem hr (point_mem i).2)).2.1

lemma plan_budget (hr : r ∈ Ioo (0:ℝ) 1) (h : Offset (u r) ξ η)
    (hm : 1 ≤ ξ*m) (hn : 0 < N) :
    ((∑ i : Fin N, (plan hr h hm).r i : ℕ):ℝ) ≤ (P r+2*ξ)*m*N := by
  rw [Nat.cast_sum]
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i : Fin N => fun _ =>
    (h.round hm (profile_mem hr (point_mem i).2)).1)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  exact hi.trans (by linarith only [mul_le_mul_of_nonneg_right (profile_sum hr hn) (Nat.cast_nonneg m : (0:ℝ) ≤ m)])

open Lean in
run_cmd do
  for n in #[``Offset, ``offset_exists, ``rounded, ``Offset.round, ``plan,
      ``plan_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end

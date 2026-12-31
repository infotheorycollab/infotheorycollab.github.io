import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Slot

/-! Existence and all-law stationary interpretation of the collision tests.
The law quantifies over bounded observables under the exact one-slot kernel.
The support argument derives positive tail mass without irreducibility. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Slot
open Set Filter Topology Drift Real
open Inputs
variable {a b p q x : ℝ}
namespace Inputs
variable (h : Inputs a b p q) (L : Law a b p q)
include L h

lemma push (u : S) (w : Ω) (hu : 0 < L.mass u) (hw : 0 < prob a b p q u w) :
    0 < L.mass (step u w) := by
  let v := step u w
  let f := fun t : S => if t = v then (1:ℝ) else 0
  have hf : ∀ t, f t ∈ Icc (0:ℝ) 1 := by intro t;unfold f;split <;> simp
  have he := L.invariant f 1 hf
  have hs : (∑' t, L.mass t*f t) = L.mass v := by simp [f]
  rw [hs] at he
  let m := fun t => ∑ z,prob a b p q t z*f (step t z)
  have hm (t : S) (z : Ω) := mul_nonneg (h.nn t z) (hf (step t z)).1
  have h₀ (t : S) : 0 ≤ m t := Finset.sum_nonneg fun i _ => hm t i
  have hp : 0 < m u := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (s:=Finset.univ) (f:=fun z =>
      prob a b p q u z*f (step u z)) (fun z _ => hm u z) (Finset.mem_univ w))
    simpa [f,v] using hw
  have hh := he.summable.le_tsum u (fun i _ => mul_nonneg (L.nn i) (h₀ i))
  rw [he.tsum_eq] at hh
  exact (mul_pos hu hp).trans_le hh

lemma support (n : ℕ) : ∃ u : S, 0 < L.mass u ∧ n < u.1 ∧ n < u.2 := by
  induction n with
  | zero =>
    obtain ⟨u,hu⟩ := StationaryQueues.positive_site L.nn L.total
    have he : 0 < ∑ z, tx (serve p q u.1 u.2) (serve q p u.2 u.1) z := by
      simp [Fintype.sum_option,Fintype.sum_bool,tx]
    obtain ⟨z,hz⟩ : ∃ z, 0 < tx (serve p q u.1 u.2) (serve q p u.2 u.1) z := by
      by_contra! hn
      exact he.not_ge (Finset.sum_nonpos (fun i _ => hn i))
    have hp : 0 < prob a b p q u (true,true,z) := mul_pos (mul_pos h.ha.1 h.hb.1) hz
    exact ⟨_,h.push L u _ hu hp,by simp [step],by simp [step]⟩
  | succ n ih =>
    obtain ⟨u,hu,h₁,h₂⟩ := ih
    have hi : u.1 ≠ 0 := by omega
    have hj : u.2 ≠ 0 := by omega
    have hp : 0 < prob a b p q u (true,true,none) := by
      simpa [prob,serve,tx,bern,hi,hj] using mul_pos (mul_pos h.ha.1 h.hb.1) h.busy
    exact ⟨_,h.push L u _ hu hp,by simpa [step] using h₁,by simpa [step] using h₂⟩

lemma left : Rows (h.kernel L) Prod.fst Prod.snd a b p q := by
  refine ⟨h.first.arrivals,h.first.control,fun u w =>
    ⟨(steps u w).1,(steps u w).2.1,(steps u w).2.2.2⟩,?_,?_⟩
  · intro x y hx hy u
    unfold Stationary.mean
    rw [tsum_fintype]
    exact h.first.row_mgf x y hx hy u
  intro n
  obtain ⟨u,hu,h₁,_⟩ := h.support L n
  exact ⟨u,hu,h₁.le⟩

lemma right : Rows (h.kernel L) Prod.snd Prod.fst b a q p := by
  refine ⟨h.second.arrivals,h.second.control,fun u w =>
    ⟨(steps u w).2.1,(steps u w).1,(steps u w).2.2.1⟩,?_,?_⟩
  · intro x y hx hy u
    unfold Stationary.mean
    rw [tsum_fintype]
    exact h.second.row_mgf x y hx hy u
  intro n
  obtain ⟨u,hu,_,h₂⟩ := h.support L n
  exact ⟨u,hu,h₂.le⟩

def meets (P : Stationary S Ω) (x : ℝ) := (∃ r, log x ≤ r ∧ Tendsto (Rows.exponent P Prod.fst) atTop (𝓝 r)) ∧
  (∃ r, log x ≤ r ∧ Tendsto (Rows.exponent P Prod.snd) atTop (𝓝 r))

theorem criterion (hx : 1 < x) : meets (h.kernel L) x ↔ OK x a b p q := by
  simp only [meets,(h.left L).criterion hx,
    (h.right L).criterion hx]
  exact ⟨fun hh => ⟨⟨h.hp.1.le,h.hp.2⟩,⟨h.hq.1.le,h.hq.2⟩,hh⟩,fun hh => hh.2.2⟩

end Inputs

def supports (x a b p q : ℝ) := ∃ (h : Inputs a b p q) (L : Law a b p q), meets (h.kernel L) x

theorem supports_iff (hx : 1 < x) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    supports x a b p q ↔ OK x a b p q := by
  constructor
  · rintro ⟨h,L,hm⟩
    exact (h.criterion L hx).mp hm
  intro hh
  obtain ⟨t,ht⟩ := hh.2.2.1
  obtain ⟨s,hs⟩ := hh.2.2.2
  have h : Inputs a b p q := ⟨ha,hb,⟨(endpoint hx ha.1 hb.1 hh.1 ht).1,hh.1.2⟩,
    ⟨(endpoint hx hb.1 ha.1 hh.2.1 hs).1,hh.2.1.2⟩⟩
  obtain ⟨L⟩ := h.existence hx ((cast_T hx ha.1 hb.1 hh.1).mpr hh.2.2.1)
    ((cast_T hx hb.1 ha.1 hh.2.1).mpr hh.2.2.2)
  exact ⟨h,L,(h.criterion L hx).mpr hh⟩

theorem stationary_three_arc (hx : 1 < x) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    (∃ p q, supports x a b p q) ↔ Region x a b ∨ Region x b a ∨
      ∃ p ∈ Ioo (0:ℝ) 1, supports x a b p (1-p) := by
  simp only [supports_iff hx ha hb]
  exact three_arc hx ha hb

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Slot
end

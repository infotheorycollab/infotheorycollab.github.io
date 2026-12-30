import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Face

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Renyi
open Filter
open scoped Topology
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

/-- The compact maximum argument works at the boundary of the simplex.
Only continuity in the weight variable for each fixed order above one
and the pointwise sandwiched-divergence limit are required. -/
theorem limit (f : ℝ → K → ℝ) (m : ℝ → ℝ)
    (hm : ∀ a, 1 ≤ a → IsGreatest (range (f a)) (m a))
    (hc : ∀ a, 1 < a → Continuous (f a))
    (hmono : ∀ x, MonotoneOn (fun a => f a x) (Ici 1))
    (hl : ∀ x, Tendsto (fun a => f a x) (𝓝[>] 1) (𝓝 (f 1 x))) :
    MonotoneOn m (Ici 1) ∧ Tendsto m (𝓝[>] 1) (𝓝 (m 1)) := by
  have h : MonotoneOn m (Ici 1) := by
    intro a ha b hb hab
    obtain ⟨x,hx⟩ := (hm a ha).1
    rw [← hx]
    exact (hmono x ha hb hab).trans ((hm b hb).2 (mem_range_self _))
  refine ⟨h,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro l hlt
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 1 < a := ha
    exact hlt.trans_le (h (mem_Ici.mpr le_rfl) ha'.le ha'.le)
  intro u hu
  have he : ∃ a, 1 < a ∧ m a < u := by
    by_contra! hb
    let t : Ioi (1:ℝ) → Set K := fun a => {x | u ≤ f a x}
    haveI : Nonempty (Ioi (1:ℝ)) := ⟨⟨2,by norm_num⟩⟩
    have hd : Directed (· ⊇ ·) t := by
      intro a b
      let c : Ioi (1:ℝ) := ⟨min a.1 b.1,show 1 < min a.val b.val from lt_min (show 1 < a.val from a.2) (show 1 < b.val from b.2)⟩
      exact ⟨c,fun x hx => le_trans hx (hmono x (show 1 < c.val from c.property).le (show 1 < a.val from a.property).le (min_le_left _ _)),
        fun x hx => le_trans hx (hmono x (show 1 < c.val from c.property).le (show 1 < b.val from b.property).le (min_le_right _ _))⟩
    have hn (a : Ioi (1:ℝ)) : (t a).Nonempty := by
      obtain ⟨x,hx⟩ := (hm a (show 1 < a.val from a.property).le).1
      exact ⟨x,(hb a a.2).trans_eq hx.symm⟩
    have hcl (a : Ioi (1:ℝ)) : IsClosed (t a) := isClosed_le continuous_const (hc a a.2)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      t hd hn (fun i => (hcl i).isCompact) hcl
    have hl' : u ≤ f 1 x := by
      apply ge_of_tendsto (hl x)
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact mem_iInter.mp hx ⟨a,ha⟩
    exact hu.not_ge (hl'.trans ((hm 1 le_rfl).2 (mem_range_self x)))
  obtain ⟨a,ha,hu'⟩ := he
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds]
    with b hb hb'
  have hb'' : 1 < b := hb
  exact (h hb''.le ha.le hb'.le).trans_lt hu'

end Renyi

open Lean in
run_cmd do
  for n in #[``Renyi.limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end

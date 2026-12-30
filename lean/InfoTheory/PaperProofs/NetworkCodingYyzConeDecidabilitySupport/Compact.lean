import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.NetworkCone
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace System
variable {n : ℕ} (D : System n) (K : Set (Space n))

def feasible : Set (Space n × ℝ) := {p | p.1 ∈ K ∧ D.positiveRank p.1 p.2 ∧ D.capped p.1}

theorem feasible_closed (hk : IsClosed K) : IsClosed (D.feasible K) := by
  have he (A : Finset (Fin n)) : Continuous (fun p : Space n × ℝ => p.1 A) :=
    (continuous_apply A).comp continuous_fst
  unfold feasible positiveRank decoded capped
  simp only [Set.ofPred_and]
  refine IsClosed.inter (hk.preimage (show Continuous (fun p : Space n × ℝ => p.1) from continuous_fst)) (IsClosed.inter ?_ ?_)
  · refine IsClosed.inter (closed_all_mem D.demands ?_) (IsClosed.inter
      (isClosed_le continuous_const continuous_snd) (IsClosed.inter
        (closed_all_mem D.src ?_) (closed_all_mem D.edges ?_)))
    · exact fun _ => isClosed_eq (he _) (he _)
    · exact fun _ => isClosed_le continuous_snd (he _)
    · exact fun _ => isClosed_le (he _) continuous_const
  · exact closed_all_mem D.src (fun _ => isClosed_le (he _) continuous_const)

theorem feasible_compact (hk : ClosedCone K) (hsub : K ⊆ D.outer)
    (hd : ∃ i, D.nonlocal i) : IsCompact (D.feasible K) := by
  let r : ℝ := D.src.card * (D.edges.card : ℝ)
  let m : Space n := fun _ => r
  refine (isCompact_Icc (a:=(0,0)) (b:=(m,(D.edges.card:ℝ)))).of_isClosed_subset
    (D.feasible_closed K hk.closed) ?_
  rintro ⟨x,t⟩ ⟨hx,hf,hc⟩
  have ho := hsub hx
  have k := box_bound (D.outer_poly ho) ho.2.1 ho.2.2 hc
  obtain ⟨i,p,hp,hpi,_⟩ := hd
  have hi : i ∈ D.src := hpi ▸ D.source p hp
  exact ⟨⟨fun A => (k A).1,hf.2.1⟩,⟨fun A => (k A).2,(hf.2.2.1 i hi).trans (hc i hi)⟩⟩

theorem feasible_zero (hk : ClosedCone K) : (0,0) ∈ D.feasible K := by
  refine ⟨hk.zero,?_,?_⟩
  · simp [positiveRank,decoded]
  · intro i _
    exact Nat.cast_nonneg _

theorem maximum (hk : ClosedCone K) (hsub : K ⊆ D.outer)
    (hd : ∃ i, D.nonlocal i) :
    ∃ p ∈ D.feasible K, ∀ q ∈ D.feasible K, q.2 ≤ p.2 := by
  obtain ⟨p,hp,hm⟩ := (D.feasible_compact K hk hsub hd).exists_isMaxOn
    ⟨_,D.feasible_zero K hk⟩ continuous_snd.continuousOn
  exact ⟨p,hp,fun _ h => hm h⟩

theorem both_maxima (hd : ∃ i, D.nonlocal i) :
    ∃ p ∈ D.feasible D.yyz, ∃ q ∈ D.feasible D.outer,
      (∀ x ∈ D.feasible D.yyz, x.2 ≤ p.2) ∧
      (∀ y ∈ D.feasible D.outer, y.2 ≤ q.2) ∧ p.2 ≤ q.2 := by
  obtain ⟨p,hp,hm⟩ := D.maximum D.yyz D.yyz_cone D.yyz_subset_outer hd
  obtain ⟨q,hq,hn⟩ := D.maximum D.outer D.outer_cone (Set.Subset.refl _) hd
  exact ⟨p,hp,q,hq,hm,hn,hn p ⟨D.yyz_subset_outer hp.1,hp.2⟩⟩

end System

open Lean in
run_cmd do
  for n in #[``System.feasible, ``System.feasible_closed, ``System.feasible_compact, ``System.feasible_zero, ``System.maximum, ``System.both_maxima] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

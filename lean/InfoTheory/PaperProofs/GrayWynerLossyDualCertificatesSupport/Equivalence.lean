import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SignalRegion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set RateLP Moments
namespace Signal
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

theorem bounded_encoders {R : Point}
    (h : R ∈ region (Layer.ofChannel W d) (Layer.ofChannel V e) p.pmf) :
    ∃ n ≤ Fintype.card X + 6, ∃ (a : Signal X n)
      (b : Fin n → Signal X (Fintype.card Y ^ Fintype.card Z))
      (c : Fin n → Signal X (Fintype.card U ^ Fintype.card T)), covers p W V d e a b c R := by
  obtain ⟨tree,hn,hf,hg,hp⟩ := (small_alphabets (decoder_bound W d) (decoder_bound V e) R).mp h
  let s : Coordinates p.pmf tree.root.n := ⟨tree.root.w,tree.root.r,tree.root.weights,
    tree.root.rows,tree.root.mean⟩
  obtain ⟨a,ha⟩ := s.exists_signal
  choose t ht using fun i => Coordinates.repack (tree.first i) (hf i)
  choose u hu using fun i => Coordinates.repack (tree.second i) (hg i)
  choose b hb using fun i => (t i).exists_signal
  choose c hc using fun i => (u i).exists_signal
  refine ⟨tree.root.n,hn,a,b,c,(covers_iff p W V d e (s := s) (t := t) (u := u)
    ha hb hc R).mpr ?_⟩
  have he : (fun i => (t i).split) = tree.first := funext ht
  have hj : (fun i => (u i).split) = tree.second := funext hu
  have heq := congrArg₂ (Tree.mk tree.root) he hj
  exact (congrArg (fun z => admits (Layer.ofChannel W d) (Layer.ofChannel V e) z R) heq).mpr hp

theorem inner_eq :
    inner p W V d e = region (Layer.ofChannel W d) (Layer.ofChannel V e) p.pmf := by
  refine Subset.antisymm (to_body p W V d e) ?_
  intro R hR
  obtain ⟨n,_,a,b,c,h⟩ := bounded_encoders p W V d e hR
  exact ⟨n,_,_,a,b,c,h⟩

theorem closed_convex :
    IsClosed (inner p W V d e) ∧ Convex ℝ (inner p W V d e) ∧
    closure (convexHull ℝ (inner p W V d e)) = inner p W V d e := by
  rw [inner_eq]
  have hc := region_closed (Layer.ofChannel W d) (Layer.ofChannel V e) p.pmf
  have hv := region_convex (Layer.ofChannel W d) (Layer.ofChannel V e) p.pmf
  exact ⟨hc,hv,by rw [hv.convexHull_eq,hc.closure_eq]⟩

theorem duality (P : Prices) (hd : ∀ x y, 0 ≤ d x y) (he : ∀ x u, 0 ≤ e x u) :
    ∃ v : ℝ, IsLeast (cost P '' inner p W V d e) v ∧ IsGreatest
      ((fun w => P.dual (Layer.ofChannel W d) (Layer.ofChannel V e) w p.pmf) ''
        Icc (0:ℝ) 1) v := by
  rw [inner_eq]
  exact strong_duality _ _ P ⟨p.nonneg,p.sum_one⟩ (Posterior.bayes_nonneg W d hd)
    (Posterior.bayes_nonneg V e he)

end Signal

open Lean in
run_cmd do
  for n in #[``Signal.bounded_encoders, ``Signal.inner_eq, ``Signal.closed_convex, ``Signal.duality] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end

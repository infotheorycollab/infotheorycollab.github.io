import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Compact
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Metric
namespace System
variable {n : ℕ} (D : System n) {x y : Space n} {r δ : ℝ}

/-- Relax only the nonautomatic direction of each equality. -/
def screen (r : ℝ) (x : Space n) (δ : ℝ) :=
  (∑ i ∈ D.src, x {i}) ≤ x D.src + δ ∧
  (∀ e ∈ D.edges, x (insert e (D.prev e)) ≤ x (D.prev e) + δ) ∧
  (∀ p ∈ D.demands, x (insert p.1 p.2) ≤ x p.2 + δ) ∧
  (∀ i ∈ D.src, r ≤ x {i} + δ) ∧
  (∀ e ∈ D.edges, x {e} ≤ 1 + δ)

lemma screen_closed (r : ℝ) :
    IsClosed {z : Space n × ℝ | D.screen r z.1 z.2} := by
  have he (A : Finset (Fin n)) : Continuous (fun p : Space n × ℝ => p.1 A) :=
    (continuous_apply A).comp continuous_fst
  unfold screen
  simp only [Set.ofPred_and]
  exact (isClosed_le (continuous_finsetSum _ (fun _ _ => he _)) ((he _).add continuous_snd)).inter
    ((closed_all_mem D.edges (fun _ => isClosed_le (he _) ((he _).add continuous_snd))).inter
    ((closed_all_mem D.demands (fun _ => isClosed_le (he _) ((he _).add continuous_snd))).inter
    ((closed_all_mem D.src (fun _ => isClosed_le continuous_const ((he _).add continuous_snd))).inter
    (closed_all_mem D.edges (fun _ => isClosed_le (he _) (continuous_const.add continuous_snd))))))

lemma screen_exact (hp : IsPolymatroid n x) (hr : 0 ≤ r) (h : D.screen r x 0) :
    x ∈ D.admissible ∧ D.positiveRank x r := by
  simp only [screen,add_zero] at h
  exact ⟨⟨le_antisymm (sum_bound hp _) h.1,fun i hi =>
    le_antisymm (h.2.1 i hi) (hp.2.1 _ _ (subset_insert ..))⟩,
    fun p hp' => le_antisymm (h.2.2.1 p hp') (hp.2.1 _ _ (subset_insert ..)),
    hr,h.2.2.2⟩

lemma screen_near (hx : x ∈ D.admissible) (hf : D.positiveRank x r)
    (hd : dist x y ≤ δ) :
    D.screen r y (((D.src.card:ℝ)+2)*δ) := by
  have hδ := dist_nonneg.trans hd
  have hb (A) := abs_le.mp (show |x A - y A| ≤ δ from by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist x y A).trans hd)
  have hm : 2*δ ≤ ((D.src.card:ℝ)+2)*δ :=
    mul_le_mul_of_nonneg_right (by simp) hδ
  have hc (A B) (he : x A = x B) : y A ≤ y B + ((D.src.card:ℝ)+2)*δ := by
    linarith only [he,hm,(hb A).1,(hb B).2]
  refine ⟨?_,fun i hi => hc _ _ (hx.2 i hi),fun p hp => hc _ _ (hf.1 p hp),?_,?_⟩
  · have h : (∑ i ∈ D.src, y {i}) ≤ ∑ i ∈ D.src, (x {i} + δ) :=
      sum_le_sum fun i _ => by linarith only [(hb {i}).1]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← show x D.src = _ from hx.1] at h
    linarith only [h,hδ,(hb D.src).2]
  · intro i hi
    linarith only [hm,hδ,hf.2.2.1 i hi,(hb {i}).2]
  · intro e he
    linarith only [hm,hδ,hf.2.2.2 e he,(hb {e}).1]

end System

open Lean in
run_cmd do
  for n in #[``System.screen_closed, ``System.screen_exact, ``System.screen_near] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end

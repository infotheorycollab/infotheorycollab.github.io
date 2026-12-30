import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RouteChain
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RouteDistance
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.TightDistance
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Identity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Gadget.Signals
namespace Route
variable {n m : ℕ} [NeZero n] {F : Signals n m} {h : Space m} {g : Space n} {ε : ℝ}

open Chain Known Known.MapEntropy
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {t d : ℕ} {G : IndexCodingInstance m} {X : Block m}

open Filter

theorem finite_distance (hn : 2 ≤ n) (hg : g ∅ = 0)
    (L : Layout G F g d X) (ht : 0 < t) :
    coneDist g ≤ ((n:ℝ)-1)*(5*(((X.card:ℝ) - savings G t)/d)) := by
  let I := maximumSet G (Word t)
  have hi : 0 < I.card := independence_pos G (Word t)
  letI : Nonempty I := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hi
    exact ⟨⟨x,hx⟩⟩
  have hs : Stable G I := maximum_stable G _
  have he : normalized I d X = savings G t / d := by
    rw [joint I hs d L.joint,div_mul_eq_div_div]
    rfl
  rw [sub_div,← he]
  exact distance hn hg (on_stable I L hs ht) (sub_nonneg.mpr (norm_cap I d ht X))

theorem lower (hn : 2 ≤ n) (hd : 0 < d) (hp : IsPolymatroid n g)
    (hT : TightPreservation n) (L : Layout G F (g + modular n) d X) :
    (d:ℝ)/(5*((n:ℝ)-1)*(2*n-1))*coneDist g ≤
      indexCodingBroadcastRate G - ((m:ℝ)-X.card) := by
  have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h2 : (0:ℝ) < 2*n-1 := by linarith
  have h3 : 0 < (n:ℝ)-1 := sub_pos.mpr h1
  have h4 : 0 < (d:ℝ) := by positivity
  have hg : (g + modular n) ∅ = 0 := by simp [modular,hp.1]
  have hh : coneDist (g + modular n) ≤
      ((n:ℝ)-1)*(5*(((X.card:ℝ) - ((m:ℝ) - indexCodingBroadcastRate G))/d)) := by
    apply ge_of_tendsto ((((savings_limit G).const_sub (X.card:ℝ)).div_const
      (d:ℝ)).const_mul 5 |>.const_mul ((n:ℝ)-1))
    filter_upwards [eventually_gt_atTop 0] with t ht using finite_distance hn hg L ht
  refine (mul_le_mul_of_nonneg_left ((matus_csirmaz hn hT g hp).2.2.trans
    (mul_le_mul_of_nonneg_left hh h2.le)) (by positivity :
      0 ≤ (d:ℝ)/(5*((n:ℝ)-1)*(2*n-1)))).trans_eq ?_
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  field_simp [h4.ne']
  <;> ring

end Route

open Lean in
run_cmd do
  for n in #[``Route.finite_distance, ``Route.lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end

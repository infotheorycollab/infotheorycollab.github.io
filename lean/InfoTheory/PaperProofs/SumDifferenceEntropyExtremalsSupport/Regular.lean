import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.GoodPairs
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}
open Filter
open scoped Topology

variable {P : ProbDist α} {f g : α × α → β} {l u v w δ : ℝ}

theorem RegularType.lower {hn : 0 < n} (H : RegularType hn P f g l u v w δ) :
    l < nats P := by
  obtain ⟨x,_,he⟩ := Finset.mem_image.mp H.1
  have hx : (x,x) ∈ sameType hn P := by simp [sameType,typeClass,he]
  simpa only [(same_margins hn hx).1] using (H.2 _ hx).1

theorem RegularType.typical {hn : 0 < n} (H : RegularType hn P f g l u v w δ) :
    (((goodPairs hn P δ).image (liftLetter g)).card:ℝ) ≤ poly β n * exp (n*(nats P+v)) := by
  apply few_types hn
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact (H.bounds hx).2

theorem RegularType.full {hn : 0 < n} (H : RegularType hn P f g l u v w δ) :
    (((sameType hn P).image (liftLetter g)).card:ℝ) ≤ poly β n * exp (n*(nats P+w)) := by
  apply few_types hn
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  have h := (H.2 x hx).2.1
  rw [(same_margins hn hx).1,joint_map] at h
  linarith

theorem exists_regular (hl : l < nats P) (hu : u < nats ((P.prod P).map f) - nats P)
    (hv : nats ((P.prod P).map g) - nats P < v)
    (hw : ∀ W : ProbDist (α × α), W.fst = P → W.snd = P → nats (W.map g) - nats P < w) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < n, ∃ R : ProbDist α,
      RegularType hn R f g l u v w d := by
  obtain ⟨d,hd,h⟩ := threshold P f g hl hu hv hw
  obtain ⟨N,hN⟩ := exists_empiricalType_approx P hd
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N] with n hn hn'
  obtain ⟨R,hR,_,hr⟩ := hN n hn hn'
  refine ⟨hn,R,hR,?_⟩
  intro x hx
  obtain ⟨ha,hb⟩ := same_margins hn hx
  exact h _ (ha.trans hb.symm) (by rw [ha]; exact hr)

open Lean in
run_cmd do
  for n in #[``RegularType.lower, ``RegularType.typical, ``RegularType.full, ``exists_regular] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end

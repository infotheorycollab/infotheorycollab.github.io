import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Achieve
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

theorem achieve_margin {e : α → ℤ} {s : Bool} {f g : α × α → β} {D : ℤ}
    (he : Function.Injective e) (hd : ∀ x, 0 ≤ e x ∧ e x ≤ D) (hD : 0 ≤ D)
    (hf : Represents e s f) (hg : Represents e (!s) g)
    {P : ProbDist α} {d v w V W : ℝ}
    (hd₀ : 0 < d) (hl : d ≤ nats P) (hu : d ≤ nats ((P.prod P).map f) - nats P)
    (hv : nats ((P.prod P).map g) - nats P ≤ v)
    (hw : ∀ U : ProbDist (α × α), U.fst = P → U.snd = P → nats (U.map g) - nats P ≤ w)
    (hV : 0 < V) (hW : 0 < W) (hv' : v < d*V) (hw' : w < d*W) :
    Achieves s V W := by
  obtain ⟨r,hr,hrd⟩ := exists_between (show max 0 (max (v/V) (w/W)) < d from
    max_lt hd₀ (max_lt ((div_lt_iff₀ hV).mpr hv') ((div_lt_iff₀ hW).mpr hw')))
  obtain ⟨hr₀,hr'⟩ := max_lt_iff.mp hr
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr'
  obtain ⟨l,hrl,hld⟩ := exists_between hrd
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt (mul_pos hr₀ hV) ((div_lt_iff₀ hV).mp h₁))
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt (mul_pos hr₀ hW) ((div_lt_iff₀ hW).mp h₂))
  exact achieve_rates he hd hD hf hg (hld.trans_le hl) (hld.trans_le hu)
    (hv.trans_lt (max_lt_iff.mp ha).2)
    (fun U x y => (hw U x y).trans_lt (max_lt_iff.mp hb).2)
    hr₀ hrl hrl (max_lt_iff.mp ha).1.le (max_lt_iff.mp hb).1.le hV.le hW.le ha' hb'

open Lean in
run_cmd do
  for n in #[``achieve_margin] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end

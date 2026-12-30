import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Decision
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge Decode
open scoped Classical
namespace Packing
variable {L Ω Z G : Type} [Fintype L] [Fintype Ω] [Fintype Z] {m : ℕ}

def matchTag (l₀ : L) (f : Ω → L → G) (s : Fin m → Ω) (obs : Fin m → G) :=
  pick l₀ fun l => (fun i => f (s i) l) = obs

theorem match_risk (P : ProbDist Ω) (Q : ProbDist Z) (l₀ l : L) (f : Ω → L → G)
    (obs : Ω → G) (ht : ∀ x, 0 < P.pmf x → f x l = obs x)
    (u : Ω → Z) (hu : P.map u = Q) (w : Z → ℝ) (v : Ω → L → ℝ)
    (hn : ∀ x j, 0 ≤ v x j)
    (hv : ∀ x j, 0 < P.pmf x → f x j = obs x → v x j = w (u x))
    (he : ∀ j, j ≠ l → mean P (fun x => v x j) ≤ 1) (d : ℝ) :
    riskOf (iidDist P m) (fun s => matchTag l₀ f s (fun i => obs (s i)) = l) ≤
      missed Q w d m + fee (Fintype.card L) d m := by
  let good := fun s : Fin m → Ω => accepts d (fun i => w (u (s i)))
  let alarm := fun j (s : Fin m → Ω) => accepts d (fun i => v (s i) j)
  have hx : riskOf (iidDist P m) good = missed Q w d m :=
    mean_project (fun _ => P) (fun _ => Q) u (fun _ => hu)
      (fun z => fault (accepts d (fun i => w (z i))))
  rw [← hx]
  refine le_trans (risk_mono _ (g:=win good (fun j => j ≠ l) alarm) ?_)
    (win_bound _ _ _ _ l (by simp) (1 / (2:ℝ)^((m:ℝ)*d)) (by positivity) ?_)
  · intro s hs h
    have pos (i : Fin m) : 0 < P.pmf (s i) := by
      by_contra! h'
      exact hs.ne' (prod_eq_zero (mem_univ i) (le_antisymm h' (P.nonneg _)))
    refine pick_ok _ _ _ (funext fun i => ht _ (pos i)) ?_
    intro j hj
    by_contra ne
    apply h.2 j ne
    have eq : (fun i => v (s i) j) = (fun i => w (u (s i))) :=
      funext fun i => hv _ _ (pos i) (congrFun hj i)
    unfold alarm
    rw [eq]
    exact h.1
  · exact fun j hj => false_alarm (fun _ => P) (fun _ x => v x j)
      (fun _ x => hn x j) (fun _ => he j hj) d
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.matchTag, ``Packing.match_risk] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end

import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassATower
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferProject
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open RateTransfer Split InfoTheory.Bridge

variable {Y' Z' T' : Type} [Fintype Y'] [Fintype Z'] [Fintype T']

/-- Five bounds on (R₃,R₂,R₁+R₂,R₁+R₂,R₁+R₂+R₃).
With only Class A ordering, repeat the first sum constraint. -/
def profile (A : DMC X Y) (B : DMC X Z) (C : DMC X T) (s : Bool)
    (l : Tower X) : Fin 5 → ℝ :=
  ![l.outer.info C,l.middle B,l.middle B + l.avg A,
    if s then l.outer.avg A else l.middle B + l.avg A,A.mutualInfo l.outer.mix]

variable {A : DMC X Y} {B : DMC X Z} {C : DMC X T} {W : DMC X V}

theorem split_profile (l : Tower X) (s : Bool)
    (hB : Degrades B W) (hC : LN W C) (hA : s = true → LN A W)
    (R : DMC X Y') (S : DMC X Z') (D : DMC X T') :
    ∃ u v : Tower X, ∀ i, profile (together A R) (together B S) (together C D) s l i ≤
      profile A B C s u i + profile R S D s v i := by
  have h := degrades_ln hB
  obtain ⟨Q,hQ⟩ := hB
  have hb := after_le h S l.outer
  have hc := after_le hC D l.outer
  have ht := together_le l.outer.mix C D
  have ht' := together_le l.outer.mix A R
  have hv := deep_swap l B R
  have hu := deep_swap l A R
  have hd := deep_le l R B
  refine ⟨future l R,past l B W Q,?_⟩
  intro i
  fin_cases i <;> simp [profile,Tower.middle,Layer.info,future_outer,past_outer l hQ,
    after_mix,after_avg,past_avg l hQ,future_avg,deep_eq]
  · linarith
  · linarith
  · linarith
  · split
    · rename_i he
      exact add_le_add le_rfl (after_le (hA he) R l.outer)
    · linarith
  · exact ht'

def pushTower (f : X → Z) (l : Tower X) : Tower Z where
  U := l.U
  weight := l.weight
  inner i := pushLayer f (l.inner i)

lemma push_outer (f : X → Z) (l : Tower X) :
    (pushTower f l).outer = pushLayer f l.outer := by
  have he : (fun i => ((pushTower f l).inner i).mix) =
      (pushLayer f l.outer).row := funext fun i => push_mix f (l.inner i)
  change ({U := l.U, weight := l.weight, row := fun i => ((pushTower f l).inner i).mix} : Layer Z) = _
  exact congrArg (fun r : l.U → ProbDist Z => ({U := l.U, weight := l.weight, row := r} : Layer Z)) he

lemma push_avg (f : X → V) (l : Tower X) (D : DMC V Y) :
    (pushTower f l).avg D = l.avg (dmcPrecomp D f) := by
  simp only [Tower.avg,pushTower,pre_avg]
  rfl

lemma profile_pre (f : V → X) (l : Tower V) (s : Bool) :
    profile (dmcPrecomp A f) (dmcPrecomp B f) (dmcPrecomp C f) s l =
      profile A B C s (pushTower f l) := by
  simp only [profile,Tower.middle,push_outer,push_avg,pre_info,pre_avg,pre_mi,push_mix]

lemma tower_succ (n : ℕ) (l : Tower (Fin (n+1) → X)) (D : DMC X Y) :
    l.avg (D.power (n+1)) =
      l.avg (together (dmcPrecomp D (head n)) (dmcPrecomp (D.power n) (tail n))) := by
  exact Finset.sum_congr rfl fun i _ => congrArg (l.weight.pmf i * ·) (succ_avg n (l.inner i) D)

lemma ln_pre (h : LN A B) (f : V → X) :
    LN (dmcPrecomp A f) (dmcPrecomp B f) := by
  intro l
  rw [pre_info,pre_info]
  exact h _

theorem split_succ (s : Bool) (hB : Degrades B W) (hC : LN W C) (hA : s = true → LN A W)
    (n : ℕ) (l : Tower (Fin (n+1) → X)) :
    ∃ (u : Tower X) (v : Tower (Fin n → X)), ∀ i,
      profile (A.power (n+1)) (B.power (n+1)) (C.power (n+1)) s l i ≤
        profile A B C s u i + profile (A.power n) (B.power n) (C.power n) s v i := by
  have hb : Degrades (dmcPrecomp B (head n)) (dmcPrecomp W (head n)) := by
    obtain ⟨Q,h⟩ := hB
    exact ⟨Q,fun x z => h _ z⟩
  obtain ⟨u,v,h⟩ := split_profile (A := dmcPrecomp A (head n)) l s hb
    (ln_pre hC (head n)) (fun e => ln_pre (hA e) (head n))
    (dmcPrecomp (A.power n) (tail n)) (dmcPrecomp (B.power n) (tail n))
    (dmcPrecomp (C.power n) (tail n))
  refine ⟨pushTower (head n) u,pushTower (tail n) v,fun i => ?_⟩
  rw [← profile_pre,← profile_pre]
  simp only [profile,Tower.middle,succ_info,succ_avg,tower_succ,splitPower]
  exact h i

open Lean in
run_cmd do
  for n in #[``profile, ``split_profile, ``pushTower, ``push_outer, ``push_avg, ``profile_pre, ``tower_succ, ``ln_pre, ``split_succ] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end

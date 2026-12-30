import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LeafRepair
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Protocol
variable {d : A → B → D → ℝ} {e : B → A → E → ℝ}
    {a : ProbDist A} {b : ProbDist B} {z : Point} {t : ℕ}

theorem saturated [Nonempty D] [Nonempty E] (h : protocol d e t a b z) :
    (z.1 = shannonEntropy a → Turns d e [true] a b z) ∧
    (z.2.1 = shannonEntropy b → Turns d e [false] a b z) ∧
    (z.1 = shannonEntropy a → z.2.1 = shannonEntropy b → protocol d e 0 a b z) := by
  obtain ⟨n,w,p,q,y,hy,ha,hb,rfl⟩ := leaf_law h
  let s : Split a := ⟨n,w,p,ha⟩
  let u : Split b := ⟨n,w,q,hb⟩
  have fa (he : (mix w y).1 = shannonEntropy a) (i : Fin n) (hi : 0 < w.pmf i) : p i = a := by
    refine s.silent ?_ hi
    change shannonEntropy a = ∑ j, w.pmf j * shannonEntropy (p j)
    rw [← he]
    simp only [mix,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,fun j => (leaf_values (hy j)).1]
  have fb (he : (mix w y).2.1 = shannonEntropy b) (i : Fin n) (hi : 0 < w.pmf i) : q i = b := by
    refine u.silent ?_ hi
    change shannonEntropy b = ∑ j, w.pmf j * shannonEntropy (q j)
    rw [← he]
    simp only [mix,Prod.fst_sum,Prod.smul_fst,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,
      fun j => (leaf_values (hy j)).2]
  refine ⟨fun he => ?_,fun he => ?_,fun h1 h2 => ?_⟩
  · obtain ⟨r,hr,ht⟩ := repair (d:=d) (e:=e) w (fun _ => a) q y
      (fun i hi => by simpa only [fa he i hi] using hy i)
    rw [← ht]
    exact Turns.right u (z:=r) hr
  · obtain ⟨r,hr,ht⟩ := repair (d:=d) (e:=e) w p (fun _ => b) y
      (fun i hi => by simpa only [fb he i hi] using hy i)
    rw [← ht]
    exact Turns.left s (z:=r) hr
  · obtain ⟨r,hr,ht⟩ := repair (d:=d) (e:=e) w (fun _ => a) (fun _ => b) y
      (fun i hi => by simpa only [fa h1 i hi,fb h2 i hi] using hy i)
    exact ⟨n,w,r,fun i => ⟨[],rfl,hr i⟩,ht.symm⟩
end Protocol
open Lean in
run_cmd do
  for n in #[``Protocol.saturated] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end

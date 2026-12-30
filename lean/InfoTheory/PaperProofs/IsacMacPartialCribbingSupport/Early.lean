import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Operation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Filter Topology
variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O] [Nonempty O]
  [Nonempty X] [Nonempty Y] [Nonempty D] [Nonempty E]
namespace Channel
variable (C : Channel A B X Y G H O D E)

theorem enlarge {n : ℕ} [NeZero n] {r s u v d e p : ℝ}
    (h : C.realizes n r s u v p) (hu : u ≤ d) (hv : v ≤ e) :
    C.realizes n r s d e p := by
  obtain ⟨P,z,ψ,a,b,hc,hg,hh,hp,ha,hb⟩ := h
  exact ⟨P,z,ψ,a,b,hc,hg,hh,hp,ha.trans hu,hb.trans hv⟩

theorem early (n : ℕ) [NeZero n] (r s : ℝ) : ∃ d e p, C.realizes n r s d e p := by
  let x := Classical.arbitrary X
  let y := Classical.arbitrary Y
  let P : Policy (Record (Mail r n) A n) (Record (Mail s n) B n) X Y G H n :=
    ⟨C.g,C.h,fun _ _ _ => x,fun _ _ _ => y⟩
  exact ⟨_,_,_,P,fun _ => ⟨ProbDist.uniform,ProbDist.uniform,fun _ => x,fun _ => y,C.g x,C.h y⟩,
    fun _ _ => Classical.arbitrary _,fun _ _ _ => Classical.arbitrary D,
    fun _ _ _ => Classical.arbitrary E,
    fun _ _ _ _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl,rfl,rfl,le_rfl,le_rfl⟩

theorem eventual_codes {x : Point} (hx : 0 ≤ x.1) (hy : 0 ≤ x.2.1)
    (hd : 0 ≤ x.2.2.1) (he : 0 ≤ x.2.2.2) (K : ℝ)
    (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ i : ℕ in atTop, ∃ p ∈ Set.Icc 0 (f i), C.realizes (i+1) x.1 x.2.1
      (x.2.2.1+K*f i) (x.2.2.2+K*f i) p) : C.achievable x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have H' (i : ℕ) : ∃ d e p, C.realizes (i+1) x.1 x.2.1 d e p ∧
      (N ≤ i → d = x.2.2.1+K*f i ∧ e = x.2.2.2+K*f i ∧ p ∈ Set.Icc 0 (f i)) := by
    by_cases hi : N ≤ i
    · obtain ⟨p,hp,hc⟩ := hN i hi
      exact ⟨_,_,p,hc,fun _ => ⟨rfl,rfl,hp⟩⟩
    obtain ⟨d,e,p,hc⟩ := C.early (i+1) x.1 x.2.1
    exact ⟨d,e,p,hc,fun h => (hi h).elim⟩
  choose d e p hc hl using H'
  have lim (a : ℝ) : Tendsto (fun i => a+K*f i) atTop (𝓝 a) := by
    simpa using (hf.const_mul K).const_add a
  refine ⟨hx,hy,hd,he,d,e,p,(lim _).congr' ?_,(lim _).congr' ?_,?_,hc⟩
  · exact (eventually_ge_atTop N).mono fun i hi => (hl i hi).1.symm
  · exact (eventually_ge_atTop N).mono fun i hi => (hl i hi).2.1.symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    ((eventually_ge_atTop N).mono fun i hi => (hl i hi).2.2.1)
    ((eventually_ge_atTop N).mono fun i hi => (hl i hi).2.2.2)
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.enlarge, ``Channel.early, ``Channel.eventual_codes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
